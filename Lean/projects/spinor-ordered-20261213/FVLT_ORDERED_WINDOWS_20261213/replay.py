"""Independent, isolated replay. The two imports are Robin's existing Boolean project."""
import io, shlex, subprocess, sys, tarfile, hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
old=root.parent/'BOOLEAN_BAND_720720_20261211'
pins={'ClippedFaces':'2b0be07ced668cf5487b84ecbde05cfc338377957c7c58a1744b660603b5f461',
      'PrimeCrystal':'cc58ddc6a1e4ea3d5f25a0cd9409dc63044d42715d6fc4b176bef49628ae7132'}
files={k:old/(k+'.lean') for k in pins}
for k,h in pins.items():
    assert hashlib.sha256(files[k].read_bytes().replace(b'\r\n',b'\n')).hexdigest()==h or hashlib.sha256(files[k].read_bytes()).hexdigest()==h
files.update({k:root/(k+'.lean') for k in ['Ordered','Band','Pad','Dyadic','Probes']})
units=sys.argv[1:] or list(files)
assert all(k in files for k in units)
script=r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
w=$(mktemp -d /tmp/fvlt-windows.XXXXXXXX)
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
""".replace('UNITS',' '.join(units))
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w') as t:
    for k in units: t.add(files[k],arcname=k+'.lean')
proc=subprocess.run(['ssh','-o','BatchMode=yes','-o','StrictHostKeyChecking=yes','nucleus','bash -c '+shlex.quote(script)],input=buf.getvalue(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
sys.stdout.buffer.write(proc.stdout)
if proc.returncode==0 and not sys.argv[1:]: (root/'NUCLEUS_REPLAY.txt').write_bytes(proc.stdout)
sys.exit(proc.returncode)
