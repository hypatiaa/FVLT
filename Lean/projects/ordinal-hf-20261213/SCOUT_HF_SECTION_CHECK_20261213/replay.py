from pathlib import Path
import subprocess, sys, shlex
p=Path(__file__).resolve().parent
base=p.parent/'SCOUT_ORDINAL_ARITH_20261213'
pins=(base/'BASELINE.sha256').read_text()+(base/'PATCH.sha256').read_text()+"""a7beb923e1c5f3cf298ce6dbb373855a607e7eda7db28c10d147d0074fed5ec5  FVLT/StageSemantics.lean
1b18e4967cc5f358b6337f6f22af67d5e0dca3682bd596974ae39ce1e2f8d81b  FVLT/FormulaFreeVars.lean
"""
def remote(cmd,data=None):
    return subprocess.run(['ssh','-o','BatchMode=yes','scout','bash -c '+shlex.quote(cmd)],input=data,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
if len(sys.argv)==1:
    cmd="""set -euo pipefail
src=$HOME/prime-hierarchy-extension-20261213
cd "$(mktemp -d /tmp/discipline-stage-check.XXXXXXXX)"
pwd
mkdir FVLT
cp "$src"/FVLT/*.lean FVLT/
sha256sum -c - <<'EOF'
"""+pins+"""EOF
head -15 FVLT/FormulaFreeVars.lean
"""
    r=remote(cmd)
    print(r.stdout.decode(),flush=True)
    r.check_returncode()
    (p/'sources.txt').write_bytes(r.stdout)
w=(p/'sources.txt').read_text().splitlines()[0]
assert w.startswith('/tmp/discipline-stage-check.') and w.split('.')[-1].isalnum()
env="""set -euo pipefail
cd """+shlex.quote(w)+"""
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
export LEAN_NUM_THREADS=1
libs=$HOME/oai_matmul_audit_20261125/clean/.lake/packages
test "$(git -C "$libs/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version
git -C "$libs/mathlib" rev-parse HEAD
export LEAN_PATH="$PWD"
for p in "$libs"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
"""
if len(sys.argv)==1:
    units=(base/'verify_hf.sh').read_text().split('for u in ')[1].split(';')[0]
    cmd=env+"for u in "+units+""" FormulaFreeVars StageSemantics; do
 echo "Checking $u"
 nice -n 10 lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o FVLT/$u.olean FVLT/$u.lean
 case "$u" in
 FormulaFreeVars|StageSemantics) nice -n 10 leanchecker "FVLT.$u"
 echo "PASS FVLT.$u";;
 esac
done
"""
    r=remote(cmd)
    (p/'new-modules.log').write_bytes(r.stdout)
    print(r.stdout.decode()[-650:],flush=True)
    r.check_returncode()
r=remote(env+"""cat > SectionCheck.lean
sha256sum SectionCheck.lean
lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o SectionCheck.olean SectionCheck.lean
leanchecker SectionCheck
echo 'PASS SectionCheck'
""",(p/'SectionCheck.lean').read_bytes())
print(r.stdout.decode())
(p/'section.log').write_bytes(r.stdout)
r.check_returncode()
