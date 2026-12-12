"""Replay the PhysLib-to-FVLT one-particle bridge on Nucleus."""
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
work=$(mktemp -d /tmp/fvlt-photon-fock.XXXXXXXX)
echo "Nucleus scratch $work"
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cd "$work"
tar -xf -
base=https://raw.githubusercontent.com/hypatiaa/FVLT
curl --retry 2 --max-time 30 -fsSL "$base/3fc75b84a5f333c575bb78907f08b34d5438dc25/Lean/projects/one-particle-fock/FockCheck.lean" -o FockCheck.full
printf '%s\n' '4fcff5c36d83b4b0168b40efe3bf16c541adf215464ef0946065f4b0fe2b5319  FockCheck.full' | sha256sum -c -
# Keep the pinned generic one-particle declarations. The later declarations
# elaborate the full 720-bin signal and are unused in the 720720 proof.
grep -q '^abbrev Signal' FockCheck.full
sed '/^abbrev Signal/,$d' FockCheck.full > FockCheck.lean
printf '\nend\nend FVLT.FockCheck\n' >> FockCheck.lean
curl --retry 2 --max-time 30 -fsSL "$base/31721f19f0de8ca05c5269e29ccdcbf93ff6fbb7/Lean/projects/vernier-photon-hall/VernierPhoton.lean" -o VernierPhoton.lean
curl --retry 2 --max-time 30 -fsSL "$base/f543915181e42b84a86f86b6945d4b56ee0bbf70/Lean/projects/one-particle-fock/DualCounts.lean" -o DualCounts.lean
lean --version
sha256sum *.lean
for unit in FockCheck VernierPhoton PhotonFock DualCounts BooleanRobin; do
    lean -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
    leanchecker "$unit"
    echo "leanchecker PASS $unit"
done
"""
bundle = io.BytesIO()
with tarfile.open(fileobj=bundle, mode="w") as archive:
    for filename in ("PhotonFock.lean", "BooleanRobin.lean"):
        archive.add(HERE / filename, arcname=filename)
result = subprocess.run(["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                         "nucleus", "bash -c " + shlex.quote(SCRIPT)],
                        input=bundle.getvalue(),
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(result.stdout)
if result.returncode == 0:
    (HERE / "NUCLEUS_REPLAY.txt").write_bytes(result.stdout)
sys.exit(result.returncode)
