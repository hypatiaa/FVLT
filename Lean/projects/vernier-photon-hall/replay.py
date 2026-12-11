"""Build the FVLT Vernier ket against the pinned PhysLib checkout on Nucleus."""

from pathlib import Path
import argparse
import io
import shlex
import subprocess
import tarfile


HERE = Path(__file__).resolve().parent
script = r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
test -z "$(git status --porcelain)"
work="$(mktemp -d /tmp/fvlt-physlib-vernier.XXXXXXXX)"
tar -xf - -C "$work"
printf 'Nucleus scratch: %s\n' "$work"
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
lean --version
cd "$work"
for unit in "$@"; do
  sha256sum "$unit.lean"
  lean -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
  leanchecker "$unit"
  printf 'leanchecker PASS %s\n' "$unit"
done
"""
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--hall", action="store_true", help="also check the signed band bridge")
args = parser.parse_args()
units = ["VernierPhoton"] + (["VernierHall"] if args.hall else [])
archive = io.BytesIO()
with tarfile.open(fileobj=archive, mode="w") as tar:
    for unit in units:
        name = unit + ".lean"
        tar.add(HERE / name, arcname=name)
result = subprocess.run(
    ["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
     "-o", "ConnectTimeout=8", "nucleus", "bash -c " + shlex.quote(script) +
     " bash " + shlex.join(units)],
    input=archive.getvalue(),
)
raise SystemExit(result.returncode)
