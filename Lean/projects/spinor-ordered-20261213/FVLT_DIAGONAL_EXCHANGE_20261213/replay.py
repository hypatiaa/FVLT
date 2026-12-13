"""Isolated Nucleus replay. Run entire chain from pinned Lean source before recording."""
from pathlib import Path
import hashlib, io, sys, tarfile, shlex, subprocess
root=Path(__file__).resolve().parent
lift=root.parent/'FVLT_SPINOR_LIFT_20261213'
windows=root.parent/'FVLT_ORDERED_WINDOWS_20261213'
crystal=root.parent/'BOOLEAN_BAND_720720_20261211'
pins={l.split()[1]:l.split()[0] for l in (lift/'NUCLEUS_REPLAY.txt').read_text().splitlines() if l.endswith('.lean') and len(l.split())==2}
pins['SquarefreeBandClip.lean']='36a6f384e14df3b59a5002b96e936162b6a05ca87b149cc7578993321ab74df2'
imports=[crystal/'ClippedFaces.lean',crystal/'PrimeCrystal.lean',root.parent/'SQUAREFREE_INTERVAL_BAND_20261207'/'SquarefreeBandClip.lean']+[windows/(k+'.lean') for k in ['Ordered','Band','Pad','Probes']]
imports += [lift/(k+'.lean') for k in ['CofactorLift','Triple','WholeBand','Projection']]
for f in imports:
    if hashlib.sha256(f.read_bytes()).hexdigest()!=pins[f.name]: raise SystemExit('changed source '+f.name)
pinpair=root.parent/'FVLT_SQUARE_PAIRING_20261213'
pair=pinpair/'SquarePairing.lean'
assert hashlib.sha256(pair.read_bytes()).hexdigest() in (pinpair/'NUCLEUS_REPLAY.txt').read_text()
sources=imports+[pair,root/'DiagonalExchange.lean']
if sys.argv[1:]:
    w=(root/'build.log').read_text().splitlines()[2]
    assert w.startswith('/tmp/fvlt-diagonal.') and w.split('.')[-1].isalnum()
    sources=sources[-1:]
cmd=r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
w=$(mktemp -d /tmp/fvlt-diagonal.XXXXXXXX)
echo "$w"
export LEAN_PATH="$w:$(lake env printenv LEAN_PATH)"
cd "$w"
tar -xf -
lean --version
sha256sum *.lean
for u in UNITS; do
    echo "Checking $u"
    lean -j2 --trust=0 -DwarningAsError=true -o "$u.olean" "$u.lean"
    leanchecker "$u"
    echo "leanchecker PASS $u"
done
""".replace('UNITS',' '.join(f.stem for f in sources))
if sys.argv[1:]: cmd=cmd.replace('$(mktemp -d /tmp/fvlt-diagonal.XXXXXXXX)',w)
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
    for f in sources: t.add(f,arcname=f.name)
p=subprocess.run(['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','nucleus','bash -c '+shlex.quote(cmd)],input=buf.getvalue(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(p.stdout)
if not sys.argv[1:]: (root/'build.log').write_bytes(p.stdout)
if p.returncode==0 and not sys.argv[1:]: (root/'NUCLEUS_REPLAY.txt').write_bytes(p.stdout)
sys.exit(p.returncode)
