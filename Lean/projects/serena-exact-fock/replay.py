"""Run from Neo with Python + tokenizers 0.22.2. Lean processes run only on Nucleus."""
from pathlib import Path
import io, json, shlex, subprocess, tarfile, zlib, hashlib, re
from tokenizers import Tokenizer
import packet_wire as wire

here = Path(__file__).resolve().parent
codec = "ExprVector ExprVectorV2 DeclVector DeclVectorV2 KernelPayload VectorMainV2".split()
mods = "Route ArithmeticWalk ExactFock".split()
sources = list(here.glob("*.lean")) + [here/"codec"/(m+".lean") for m in codec]
def remote(script, files=()):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf,mode="w") as arc:
        for f in files:
            arc.add(f,arcname=f.name)
    return subprocess.run(["ssh","-o","BatchMode=yes","-o","StrictHostKeyChecking=yes","nucleus",
        "bash -c "+shlex.quote(script)],input=buf.getvalue(),stdout=subprocess.PIPE,check=True).stdout

setup = """
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
"""
work = remote(setup+'mktemp -d /tmp/serena-rational.XXXXXXXX').decode().strip()
assert re.fullmatch(r"/tmp/serena-rational\.[a-zA-Z0-9]+",work)
print(work,flush=True)
start = setup + f'export LEAN_PATH="{work}:$(lake env printenv LEAN_PATH)"\ncd {work}\ntar xf -\n'
build = start + """
{
lean --version
git -C "$HOME/physlib" rev-parse HEAD
git -C "$HOME/physlib/.lake/packages/mathlib" rev-parse HEAD
sha256sum *.lean
for u in Route ArithmeticWalk ExactFock FockCheck VernierPhoton Walker Branch Realize Evaluate; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$u.olean" "$u.lean"
  leanchecker "$u"
  echo "leanchecker PASS $u"
done
lean --run Trace.lean Evaluate Serena.ExactFock.state Serena.ExactFock.one_particle Serena.ExactFock.root Serena.ExactFock.agrees Rat.div Rat.divInt Serena.Arithmetic.Walk.turn Serena.Arithmetic.cast_turn Serena.Arithmetic.realize Serena.Walker.light FVLT.VernierPhoton.beat Real.pi Complex.exp Real.sqrt Serena.Walker.atSite Serena.Walker.move
for u in """+" ".join(codec)+"""; do
  lean -j1 -o "$u.olean" "$u.lean"
done
for u in Route ArithmeticWalk ExactFock; do
  lean --run ExportHeldout.lean "$u" "$u.jsonl"
done
} >&2
tar czf - Route.jsonl ArithmeticWalk.jsonl ExactFock.jsonl
"""
# Keep the human-readable build log separate from the binary return stream.
build = build.replace("} >&2","} > build.log 2>&1").replace("tar czf -","tar czf - build.log")
payload=remote(build,sources)
tokenizer=Tokenizer.from_file(str(here/"dag-tokenizer.json"))
assert tokenizer.get_vocab_size()==4096
def digest(data): return hashlib.sha256(data).hexdigest()
decoded=[]
with tarfile.open(fileobj=io.BytesIO(payload)) as arc:
    log=work+"\n"+arc.extractfile("build.log").read().decode()
    assert "sorryAx" not in log and "Classical.choice" not in log.split("leanchecker PASS ExactFock")[0]
    for m in mods:
        records=[json.loads(x) for x in arc.extractfile(m+".jsonl").read().splitlines()]
        ids=tokenizer.encode(wire.dag_bytes_to_text(wire.encode(records)),add_special_tokens=False).ids
        packed=zlib.compress(wire.pack_ids(ids,12))
        f=here/(m+".dtk.zlib")
        f.write_bytes(packed)
        data=wire.decode(wire.decompress_dag_tokens(f.read_bytes(),tokenizer.get_vocab()))
        assert data==records
        dst=here/(m+".decoded.jsonl")
        wire.write_jsonl(dst,data)
        decoded.append(dst)
        log+=f"{m} {len(ids)} tokens, 12 bits, {len(records)} packets recovered exactly; SHA256 {digest(packed)}\n"
log+="tokenizer SHA256 "+digest((here/"dag-tokenizer.json").read_bytes())+"\n"
result=remote(start+"""
for u in Route ArithmeticWalk ExactFock; do
 lean --run VectorMainV2.lean verify-audit "$u" "$u.decoded.jsonl" > "$u.audit.json"
done
tar czf - Route.audit.json ArithmeticWalk.audit.json ExactFock.audit.json
""",decoded)
with tarfile.open(fileobj=io.BytesIO(result)) as arc:
    for m in mods:
        raw=arc.extractfile(m+".audit.json").read()
        audit=json.loads(raw)
        rows=audit["declarations"]
        assert len(rows)==audit["matched"]==len(wire.read_jsonl(here/(m+".decoded.jsonl")))
        assert all(set(r["transitiveAxioms"]) <= {"propext","Quot.sound"} for r in rows)
        (here/(m+".audit.json")).write_bytes(raw)
        log+=f"{m}: {len(rows)} matches, {audit['recheckedTheorems']} theorem bodies rechecked\n"
(here/"NUCLEUS_REPLAY.txt").write_bytes(log.encode())
print(log[-700:])
