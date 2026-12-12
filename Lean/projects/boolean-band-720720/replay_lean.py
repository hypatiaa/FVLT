"""Check the fixed-wheel clipping theorem under the pinned Nucleus toolchain."""
from pathlib import Path
import io
import shlex
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
script = r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
w=$(mktemp -d /tmp/boolean-band-lean.XXXXXXXX)
export LEAN_PATH="$w:$(lake env printenv LEAN_PATH)"
cd "$w"
tar -xf -
url="https://raw.githubusercontent.com/hypatiaa/FVLT/272d2208c77415c5ea17d86fcc84c452cbd0b094/Lean/projects/square-root-cancellation/squarefree-band-clipping/SquarefreeBandClip.lean"
curl --retry 2 --max-time 30 -fsSL "$url" -o SquarefreeBandClip.lean
lean --version
sha256sum *.lean
for unit in SquarefreeBandClip ClippedFaces PrimeCrystal AggregateFaces; do
    lean -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
    leanchecker "$unit"
    echo "leanchecker PASS $unit"
done
"""
bundle = io.BytesIO()
with tarfile.open(fileobj=bundle, mode="w") as t:
    for f in ("ClippedFaces.lean","PrimeCrystal.lean","AggregateFaces.lean"):
        t.add(here/f, arcname=f)
r = subprocess.run(["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                    "nucleus", "bash -c " + shlex.quote(script)],
                   input=bundle.getvalue(),
                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(r.stdout)
if not r.returncode:
    (here/"NUCLEUS_LEAN_REPLAY.txt").write_bytes(r.stdout)
sys.exit(r.returncode)
