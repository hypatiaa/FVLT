"""Independent replay, with generated output under mktemp and no project builds."""
from pathlib import Path
import hashlib, subprocess, io, tarfile, shlex, sys, re

root=Path(__file__).resolve().parent
source=root.parent/'SCOUT_HF_BASELINE_20261213/audit'
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
for row in (root/'SCOUT_SOURCE_SHA256').read_text().splitlines():
    h,name=row.split('  ',1)
    assert sha(source/name)==h, name
assert sha(root/'OrdinalGraphIndependent.lean')=='e1826999e8749b785ae805051b51ad8d6d95b7a7c8b6050cbad9b698cadc4990'
assert sha(source/'FVLT/PowerGraph.lean')=='d8bcd90b1c5911297eb740f81367b491b095472e6f5be42feb104d547cb8d09c'
files={p.stem:p for p in (source/'FVLT').glob('*.lean')}
files.update({p.stem:p for p in root.glob('OrdinalGraph*.lean')})
order=[]
def visit(unit):
    if unit in order: return
    for dep in re.findall(r'^import FVLT\.(\w+)',files[unit].read_text(encoding='utf8'),re.M):
        visit(dep)
    order.append(unit)
visit('OrdinalGraphAgreement')
audits=['#print axioms FVLT.PrimeBoundary.Hierarchy.Arith.OrdinalGraphIndependent.'+name for name in re.findall(r'^theorem (\w+)',files['OrdinalGraphIndependent'].read_text(encoding='utf8'),re.M)]
audit=('import FVLT.OrdinalGraphAgreement\n'+'\n'.join(audits)+'\n#print axioms FVLT.PrimeBoundary.Hierarchy.Constructible.bitArithmetic\n').encode()
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
    for unit in order: t.add(files[unit],arcname='FVLT/'+unit+'.lean')
    f=tarfile.TarInfo('AuditIndependent.lean')
    f.size=len(audit)
    t.addfile(f,io.BytesIO(audit))
script=r"""
set -euo pipefail
umask 077
hostname
w=$(mktemp -d /tmp/scout-hf-ord-cross.XXXXXXXX)
cd "$w"
echo "$w"
mkdir -p lib/FVLT
envroot="$HOME/oai_matmul_audit_20261125/clean"
math="$envroot/.lake/packages/mathlib"
pin=$(git -C "$math" rev-parse HEAD)
echo "Mathlib $pin"
test "$pin" = d13f23b723b8a846827a245b89c10fc7d3f11612
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
lean --version
lean --version | grep -q 'version 4.34.1,'
export LEAN_NUM_THREADS=1
export LEAN_PATH="$w/lib"
for d in "$envroot"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$d"; done
tar xf -
sha256sum FVLT/*.lean AuditIndependent.lean
for unit in ORDER; do
    echo "Compile $unit"
    lean -j1 --trust=0 -DautoImplicit=false -DwarningAsError=true -o lib/FVLT/$unit.olean FVLT/$unit.lean
    leanchecker -v FVLT.$unit
    echo "PASS FVLT.$unit"
done
lean -j1 --trust=0 -DautoImplicit=false -DwarningAsError=true AuditIndependent.lean
""".replace('ORDER',' '.join(order))
print('Checking',len(order),'modules',flush=True)
proc=subprocess.run(['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','scout','bash -c '+shlex.quote(script)],input=buf.getvalue(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
log=proc.stdout.decode('utf8')
if proc.returncode:
    (root/'FAILED.log').write_bytes(proc.stdout)
    sys.stdout.buffer.write(proc.stdout[-1900:])
    sys.exit(proc.returncode)
for name in order:
    assert sha(files[name])+'  FVLT/'+name+'.lean' in log
    assert 'PASS FVLT.'+name+'\n' in log
axioms=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log)
focus=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]",log.split('Compile OrdinalGraphAgreement\n')[-1])
assert len(focus)==16, focus
assert sum(n.startswith('FVLT.PrimeBoundary.Hierarchy.Crosscheck.') for n,_ in focus)==3
assert len(set(n for n,_ in focus))==15
for n,a in axioms:
    assert set(re.split(r',\s*',a))<={'propext','Classical.choice','Quot.sound'},(n,a)
(root/'SCOUT_REPLAY.log').write_bytes(proc.stdout)
(root/'AuditIndependent.lean').write_bytes(audit)
print('PASS',len(order),'leanchecker checks,',len(axioms),'axiom reports,',len(focus),'focused reports')
print(log[-1450:])
