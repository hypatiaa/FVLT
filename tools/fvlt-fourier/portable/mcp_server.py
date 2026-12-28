# FVLT Fourier 0.28.0
"""Hermes stdio interface to the pinned stage toolkit. Use CLI for other reviewed archives."""
from pathlib import Path
import json, subprocess, sys, tempfile
from typing import Literal

HERE = Path(__file__).resolve().parent
ROOT = HERE / "stage"
PIN = "031c1944066d9f3b39dda498eaca8d8222faaf4590913fc28e28c06c32edb1b7"
GRAPH = ROOT / "dag/stage.json"

def run(*args, data=None, allow=(), timeout=120):
    proc = subprocess.run([sys.executable, "-B", "-X", "utf8", *map(str,args)],
        cwd=ROOT, input=json.dumps(data) if data is not None else "", capture_output=True,
        encoding="utf8", timeout=timeout)
    if proc.returncode not in (0,*allow):
        raise ValueError((proc.stderr or proc.stdout)[-1200:])
    return json.loads(proc.stdout)

def work():
    return Path(tempfile.mkdtemp(prefix="fvlt-"))

import hashlib
import os

def verify_public():
    """Check public sources, compiled graph and sanitized replay evidence offline."""
    evidence = json.loads((ROOT/"evidence.json").read_bytes())
    result = evidence["result"]
    graph = json.loads(GRAPH.read_bytes())
    def require(ok, label):
        if not ok:
            raise ValueError(label)
    def sha(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    require(result["archive_sha256"] == PIN and result["status"] == "PASS", "baseline")
    require(result["leanchecker"] == 41 and result["audited"] == 419, "coverage")
    sources = {p.relative_to(ROOT/"src").as_posix():sha(p) for p in (ROOT/"src").rglob("*.lean")}
    require(len(sources)==43 and sources == evidence["sources"], "source digest")
    require(sha(GRAPH) == evidence["graph"], "graph digest")
    require({m["id"]:m["sha256"] for m in graph["modules"]} == evidence["compiled"], "modules")
    require({t["id"]:sorted(t["axioms"]) for t in graph["theorems"]} == evidence["axioms"], "axioms")
    require(len(evidence["axioms"])==419 and len(evidence["compiled"])==41, "counts")
    return dict(status="PASS", summary=graph["summary"], graph_sha256=sha(GRAPH),
                archive_sha256=PIN, audited=419, sources=len(sources))

def external(operation):
    runner = os.environ.get("FVLT_STAGE_RUNNER", "")
    if os.environ.get("FVLT_ALLOW_STAGE_RUNNER")!="1" or not Path(runner).is_absolute():
        raise ValueError("External execution disabled. Configure FVLT_STAGE_RUNNER and FVLT_ALLOW_STAGE_RUNNER.")
    verify_public()
    request = dict(operation=operation, archive_sha256=PIN, source_dir=str(ROOT/"src"))
    proc = subprocess.run([runner], input=json.dumps(request), encoding="utf8",
                          capture_output=True, timeout=3400, check=True)
    report = json.loads(proc.stdout)
    if not isinstance(report, dict) or report.get("archive_sha256") != PIN:
        raise ValueError("Runner response lacks matching baseline digest")
    return dict(mode="external", operation=operation, runner_report=report)

def replay(operation: Literal["verify","replay"]="verify") -> dict:
    """Verify public Stage evidence offline. Explicit replay requires an enabled external runner."""
    if operation=="verify":
        return dict(mode="offline",integrity=verify_public(),
                    receipt=json.loads((ROOT/"evidence.json").read_bytes())["result"])
    return external("replay")


def formula(operation: Literal["audit","compare","controls","fuzz"]="controls",
            document: dict | None=None, cases:int=300, seed:int=2594, depth:int=4,
            emit_lean:bool=False) -> dict:
    """Audit SetFormula, S2Formula or L1Formula JSON constructor trees, compare finite valuations, run negative controls or fuzz. Optional Lean output in new scratch. Sampling is not a proof."""
    args=["formula/fvlt-formula-audit",operation]
    if operation in ("audit","compare"):
        if document is None or len(json.dumps(document))>64000:
            raise ValueError("Supply a constructor document up to 64000 JSON characters.")
        args.append("-")
    if operation=="fuzz":
        if not 1<=cases<=(100 if emit_lean else 10000) or not 0<=depth<=6:
            raise ValueError("Use 1..10000 cases (100 with emit_lean), depth 0..6.")
        args.extend(["--cases",cases,"--seed",seed,"--depth",depth])
    if emit_lean:
        path=work()/"Regression.lean"
        args.extend(["--lean",path])
    answer=run(*args,data=document,allow=(1,))
    if emit_lean and path.is_file():
        answer["generated_lean"]=str(path)
    return answer

def dag(operation: Literal["summary","lookup","verify","export"]="summary",
        name:str="", offset:int=0, limit:int=15) -> dict:
    """Read the V2 compiled Lean graph. Look up a theorem, module or declaration by full or short name. Verify the graph offline, or export it again from the configured external runner."""
    if operation=="export":
        return external("export")
    if operation=="verify":
        return verify_public()
    g=json.loads(GRAPH.read_bytes())
    if operation=="summary":
        return dict(summary=g["summary"],path=str(GRAPH),orientation="dependent to prerequisite")
    if not name or not 1<=limit<=50 or offset<0:
        raise ValueError("Use name, limit 1..50 and nonnegative offset.")
    for section in ("theorems","modules","declarations"):
        matches=[x for x in g[section] if x["id"]==name or x["id"].endswith("."+name)]
        if matches:
            return dict(section=section,total=len(matches),records=matches[offset:offset+limit])
    return dict(total=0,records=[])

def serve():
    # Reuse the validated FVLT transport in this process only.
    sys.path.insert(0,str(HERE/'fourier'))
    import transport as wire
    class UnifiedServer(wire.FVLTFourierServer):
        def handle(self, request):
            reply=super().handle(request)
            if reply and "result" in reply and request.get("method")=="initialize":
                result=reply["result"]
                result["serverInfo"]["title"]="FVLT Fourier and Stage"
                iso=" Isolated prediction mode (FVLT_JEPA_ISOLATED=1) is active: JEPA mask/reveal and KnotPhase reveal are disabled on this server." if os.environ.get("FVLT_JEPA_ISOLATED")=="1" else ""
                result["instructions"]=result["instructions"].replace("Read-only computational workbench","Computational workbench",1)+" Stage checks default to offline. Explicit replay/export requires an enabled external runner. FormulaAudit emit_lean writes a regression file. PairedFourier uses positive-angle exp(+2*pi*i*t) turns. KnotPhase predicts finite row excess bounds. Run fidelity before JEPA and Comparator freeze. JEPA writes a local SQLite ledger (FVLT_JEPA_DB or ../jepa-v1.sqlite3); set FVLT_JEPA_ISOLATED=1 in predictor sessions to disable target reveal on the same server."+iso
            return reply
    wire.FVLTFourierServer=UnifiedServer
    assert len(wire.TOOLS)==37
    ro_ann=dict(readOnlyHint=True,idempotentHint=True,destructiveHint=False,openWorldHint=False)
    rw_ann=dict(readOnlyHint=False,idempotentHint=False,destructiveHint=False,openWorldHint=False)
    def register(tool_id,func,modes,annotations=None,**fields):
        def invoke(**kw):
            try:
                return func(**kw)
            except wire.engine.ToolError:
                raise
            except (ValueError, subprocess.SubprocessError, OSError, RuntimeError) as e:
                if tool_id == 'Comparator':
                    if isinstance(e,comparator.ComparatorSetupError):
                        raise wire.engine.ToolError('STAGE_ERROR',str(e)) from None
                    if isinstance(e,ValueError):
                        raise wire.engine.ToolError('INVALID_ARGUMENT',str(e)[:1200]) from None
                    raise wire.engine.ToolError('STAGE_ERROR','Comparator storage or Lean runtime unavailable') from None
                raise wire.engine.ToolError('STAGE_ERROR',str(e)[:1200])
        fields['operation']=dict(type='string',enum=modes,default=modes[0])
        wire.TOOLS.append(dict(name=tool_id,description=func.__doc__,inputSchema=dict(type='object',
            properties=fields,required=[],additionalProperties=False),annotations=annotations or ro_ann))
        wire.TOOL_HANDLERS[tool_id]=invoke
    register('StageReplay',replay,['verify','replay'],annotations=ro_ann)
    register('FormulaAudit',formula,['controls','audit','compare','fuzz'],annotations=rw_ann,
        document=dict(type='object',additionalProperties=True),cases=dict(type='integer',minimum=1,maximum=10000),
        seed=dict(type='integer'),depth=dict(type='integer',minimum=0,maximum=6),emit_lean=dict(type='boolean'))
    register('DagExport',dag,['summary','lookup','verify','export'],annotations=ro_ann,name=dict(type='string'),
             offset=dict(type='integer',minimum=0),limit=dict(type='integer',minimum=1,maximum=50))
    assert len(wire.TOOLS)==len({t["name"] for t in wire.TOOLS})==40
    def paired(**kw):
        """Local paired binary/ternary Fourier instrument. pair lifts primes p,q (default 3,7) to a symmetric triple at 3s. triple reads p,q,r and recovers a pair only on the symmetric slice. Spin s=numerator/denominator. curve37 reads both traces and the Euler correction at good prime p. Phasors use exp(+2*pi*i*t) (positive-angle turns, opposite sign to negative-sign forward DFT). Complex values are approximate [real,imaginary]."""
        try:
            proc = subprocess.run([sys.executable,'-I',str(Path(__file__).resolve().with_name('paired_readout.py'))],
                input=json.dumps(kw), capture_output=True, encoding='utf-8', timeout=18, check=True)
            result = json.loads(proc.stdout)
        except (OSError,subprocess.SubprocessError,ValueError) as e:
            raise wire.engine.ToolError('READER_UNAVAILABLE','Check the paired local reader.') from e
        if 'error' in result:
            raise wire.engine.ToolError('INVALID_ARGUMENT',result['error'])
        return result
    prime_input = dict(type='integer', minimum=2, maximum=100000)
    register('PairedFourier',paired,['pair','triple','curve37'],annotations=ro_ann,p=prime_input,q=prime_input,r=prime_input,
             numerator=dict(type='integer',minimum=-10**9,maximum=10**9),
             denominator=dict(type='integer',minimum=1,maximum=10**9))
    assert len(wire.TOOLS)==len({t["name"] for t in wire.TOOLS})==41
    from knot_phase import install
    install(wire)
    assert len(wire.TOOLS)==len({t['name'] for t in wire.TOOLS})==42
    import jepa
    jepa.install(wire)
    assert len(wire.TOOLS)==43
    import comparator
    string=dict(type='string')
    register('Comparator',comparator.run,['list','fidelity','freeze','show','check'],annotations=rw_ann,
             challenge=string,digest=string,proof=string,candidate=string,reading=string,fidelity_receipt=string,frozen_receipt=string,probe_row=dict(type="array",items=dict(type="integer")))
    import rule30
    rule30.install(wire, register)
    assert len(wire.TOOLS)==len({t["name"] for t in wire.TOOLS})==45
    import signed_tools
    signed_tools.install(wire, register)
    import orbit_guard
    orbit_guard.install(wire, register)
    import combined_instrument
    combined_instrument.install(wire, register)
    return wire.main()

if __name__=="__main__":
    sys.exit(serve())
