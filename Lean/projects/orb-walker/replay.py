"""Replay the single-particle walker on Nucleus."""
from pathlib import Path
import io
import shlex
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
SCRIPT = r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
work=$(mktemp -d /tmp/orbwalker-clean.XXXXXXXX)
echo "Nucleus scratch $work"
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cd "$work"
tar -xf -
lean --version
sha256sum *.lean
for unit in FockCheck VernierPhoton Walker; do
    lean -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
    leanchecker "$unit"
    echo "leanchecker PASS $unit"
done
"""
bundle = io.BytesIO()
with tarfile.open(fileobj=bundle, mode="w") as archive:
    for filename in ("FockCheck.lean", "VernierPhoton.lean", "Walker.lean"):
        archive.add(HERE / filename, arcname=filename)
result = subprocess.run(["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                         "nucleus", "bash -c " + shlex.quote(SCRIPT)],
                        input=bundle.getvalue(),
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(result.stdout)
if result.returncode == 0:
    assert b"sorryAx" not in result.stdout and b"leanchecker PASS Walker" in result.stdout
    (HERE / "NUCLEUS_REPLAY.txt").write_bytes(result.stdout)
sys.exit(result.returncode)
