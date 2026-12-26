"""Frozen-prefix comparator. Trusted targets installed offline, proof-only tactics over MCP."""
import hashlib,json,os,re,subprocess,tempfile,time
from pathlib import Path
import fidelity as fd
import structure253 as st
ROOT=Path(__file__).resolve().parent/'targets'
VER='leanprover--lean4---v4.35.0'
ALLOW={'propext','Classical.choice','Quot.sound'}
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
class ComparatorSetupError(RuntimeError):
    """Actionable configuration error with no host details."""

def receipt_dir():
    override=os.environ.get('FVLT_COMPARATOR_DIR','').strip()
    return Path(override).expanduser() if override else Path.home()/'.fvlt-comparator'

def read_freeze(key):
    if not re.fullmatch('[a-f0-9]{64}',key):
        raise ValueError('Supply frozen_receipt')
    path=receipt_dir()/(key+'.json')
    failure='Missing or stale fidelity freeze'
    try:
        if not path.is_file():
            raise ValueError(failure)
        data=path.read_bytes().decode('utf8')
        if sha(data)!=key:
            raise ValueError(failure)
        locked=json.loads(data)
    except (OSError,UnicodeError,json.JSONDecodeError,RecursionError):
        raise ValueError(failure) from None
    if not isinstance(locked,dict) or not isinstance(locked.get('fidelity'),dict) or 'reading' not in locked['fidelity']:
        raise ValueError(failure)
    return locked

def save(r):
    data=json.dumps(r,sort_keys=True,ensure_ascii=True)
    key=sha(data)
    folder=receipt_dir()
    folder.mkdir(mode=0o700,parents=True,exist_ok=True)
    try:
        with (folder/(key+'.json')).open('x') as f:f.write(data)
    except FileExistsError:
        if (folder/(key+'.json')).read_text()!=data:raise ValueError('receipt mismatch')
    return dict(r,receipt=key)
def compile_src(src,name,frontier=False,replay=False):
    lean=Path.home()/'.elan/toolchains'/VER/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    if not lean.is_file():
        raise ComparatorSetupError('Install Lean 4.35.0 via elan for freeze and check. List, show and fidelity work without Lean.')
    with tempfile.TemporaryDirectory() as t:
        p=Path(t)/'Check.lean'
        p.write_bytes((src+'\n#print axioms '+name+'\n').encode())
        env={k:v for k,v in os.environ.items() if k.upper() not in ('LEAN_PATH','LEAN_SRC_PATH','LEAN_SYSROOT')}
        flags=[]
        if frontier:
            meta=ROOT/'runtime.json'
            if not meta.exists():raise ComparatorSetupError('Run prepare_frontier.py in a trusted Mathlib lake env first')
            local=json.loads(meta.read_text(encoding='utf8'))
            for key in ('Mod9Energy.lean','CubicSupport.lean','Mod9Energy.olean','CubicSupport.olean','mathlib.path'):
                if st.digest(ROOT/key)!=local.get(key):raise ValueError('Rebuild changed Lean dependency '+key)
            env['LEAN_PATH']=str(ROOT)+os.pathsep+(ROOT/'mathlib.path').read_text(encoding='utf8').strip()
            env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
            if replay:flags=['-o','Check.olean','-DwarningAsError=true']
        a=subprocess.run([str(lean),*flags,'-j1','-M16384' if frontier else '-M1024','-T400000',p.name],cwd=t,env=env,capture_output=True,timeout=100 if frontier else 30)
        out=(a.stdout+a.stderr).decode('utf8','replace').strip()
        m=re.search("'"+name+r"' depends on axioms: \[([^\]]*)\]\s*$",out)
        axs=sorted(set(m[1].split(', '))) if m else ([] if out.endswith("'"+name+"' does not depend on any axioms") else None)
        if frontier and replay and not a.returncode and axs is not None and set(axs)<=ALLOW:
            env['LEAN_PATH']=t+os.pathsep+env['LEAN_PATH']
            b=subprocess.run([str(lean.parent/('leanchecker.exe' if os.name=='nt' else 'leanchecker')),'Check'],cwd=t,env=env,capture_output=True,timeout=90)
            if b.returncode:return b.returncode,(b.stdout+b.stderr).decode(errors='replace')[-1400:],axs
        return a.returncode,out[-1800:],axs
def run(operation='list',challenge='',digest='',proof='',candidate='',reading='',fidelity_receipt='',frozen_receipt='',probe_row=None):
    """JEPA companion 0.25.4. For the cubic witness request show cubicIngham (convolution implication) or cubicCoordinates (conditional bridge only). Read frontier for assumptions and remaining obligations. Supply M1:: JSON reading at fidelity and freeze. Use check with proof tactics, digest and frozen_receipt. Frontier acceptances require leanchecker. List trusted Lean targets, For cutoff62 include probe_row (your row at x=62,d=7) at fidelity and freeze. Call show then fidelity with reading matching definition, freeze with reading + fidelity_receipt, check with frozen_receipt from freeze, show statement, check with challenge + digest + proof (tactic lines only, Greek γ, δ, ε and subscript ₁ allowed). Exact locked prefix, Lean 4.35 and axiom audit. Legacy scalar checks do not replay. Strict inline grammar, at most 32 lines and 1800 characters. Build multi-module proofs offline. Set FVLT_COMPARATOR_DIR to redirect receipts. A failed tactic leaves the claim unresolved."""
    targets={f.stem:f for suffix in ('*.lean','*.prefix') for f in ROOT.glob(suffix) if f.stem not in {'Mod9Energy','CubicSupport'}}
    names=sorted(targets)
    if operation=='list':return dict(challenges=names,frontiers=[n for n in names if (ROOT/(n+'.json')).exists()],tactics='rfl simp grind omega decide trivial assumption contradiction constructor intro cases exact apply rw',method='FVLT locked prefix v1')
    if challenge not in names:raise ValueError('unknown challenge')
    src=targets[challenge].read_text(encoding='utf8').rstrip()+'\n'
    if not src.endswith(':= by\n') or not re.search(r'^theorem '+re.escape(challenge)+r'\b',src,re.M):raise ValueError('bad target')
    key=sha('FVLT1\n'+VER+'\n'+src)
    spec=st.load(challenge,ROOT)
    if spec:key=fd.digest([key,spec,st.digest(Path(__file__)),st.digest(Path(st.__file__))])
    r=dict(challenge=challenge,digest=key,target=src,toolchain=VER,method='FVLT locked prefix v1',operation=operation)
    if challenge=='cutoff62' and sha(src)!='ba22f901c2ee6008d06b1b4cfc694f73f1d374d32e05db43a3deaab001027f49':raise ValueError('Cutoff probe source drift')
    intent=fd.FULL if challenge=='cutoff62' else 'Lean:'+challenge+':'+key
    if spec:
        intent='M1::'+json.dumps(spec['contract'],ensure_ascii=False,separators=(',',':'))
        r.update(frontier=spec,method='locked Lean obligation with dependency hashes')
    r.update(definition=intent,scope='Only the displayed Lean target. No transfer to a broader claim.')
    r.update(proof_scope=dict(checked_statement=src,challenge_id=challenge,
        broader_claim_verified=False,scope_transfer="Requires a separate Lean proof",kernel_replayed=False,
        limitation=("Scalar transport identity only. No donor existence, capacity, or convergence conclusion." if challenge=="transportCost" else "Only the locked theorem with its displayed hypotheses.")))
    if operation=='show':return r
    if operation in ('fidelity','freeze'):
        report=fd.review(intent,reading,dict(challenge=challenge,digest=key),probe_row)
        if operation=='fidelity':return report
        fd.require_pass(report,fidelity_receipt)
        r.update(fidelity=report)
    if operation=='freeze':
        if candidate or proof:raise ValueError('freeze separately')
        rc,out,axs=compile_src(src+'  sorry',challenge,bool(spec))
        if rc or axs is None or 'sorryAx' not in axs:raise RuntimeError('template elaboration failed')
        return save(dict(r,status='frozen template only',time_ns=time.time_ns()))
    if operation!='check' or digest!=key:raise ValueError('expected exact frozen digest')
    locked=read_freeze(frozen_receipt)
    if locked.get('operation')!='freeze' or locked.get('digest')!=key or locked.get('definition')!=intent:
        raise ValueError('Missing or stale fidelity freeze')
    report=fd.review(intent,locked["fidelity"]["reading"],dict(challenge=challenge,digest=key),locked.get('fidelity',{}).get('probe_row'))
    if locked.get('fidelity')!=report:raise ValueError('Definition changed since freeze')
    r.update(frozen_receipt=frozen_receipt,fidelity=report)
    if candidate:
        if proof or not candidate.startswith(src):raise ValueError('target changed')
        proof=candidate[len(src):]
    if not proof.strip() or len(proof)>1800 or len(proof.splitlines())>32:raise ValueError('empty or oversized proof')
    lines=[s.strip() for s in proof.splitlines() if s.strip()]
    for s in lines:
        if not re.fullmatch(r'(?:rfl|simp|grind|omega|decide|trivial|assumption|contradiction|constructor|intro|cases|exact|apply|rw)(?: [a-zA-Z0-9_γδε₁., \[\]()]+)?',s) or re.search(r'\b(sorry|admit|native_decide|run_tac|by|axiom|unsafe|import|set_option|ofReduceBool|ofReduceNat)\b',s):
            raise ValueError('outside proof grammar')
    submitted=src+''.join('  '+s+'\n' for s in lines)
    rc,out,axs=compile_src(submitted,challenge,bool(spec),True)
    ok=rc==0 and axs is not None and set(axs)<=ALLOW
    r['proof_scope']['kernel_replayed']=bool(spec and ok)
    return save(dict(r,submission=submitted,source_sha256=sha(submitted),exit=rc,diagnostic=out,axioms=axs,status='accepted' if ok else 'unresolved',time_ns=time.time_ns()))
