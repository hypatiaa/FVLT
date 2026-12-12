"""Rebuild the joined Vernier and policy-3 Lean declarations on Nucleus."""
import io
from pathlib import Path
import shlex
import subprocess
import sys
import tarfile

HERE = Path(__file__).resolve().parent
REVISION = "08f1b3920b6138f3d170875b60c67fef7139d2f5"
CHECKED_DEPS = [
    "farey-character-bridge/CrystalBridge.lean",
    "square-root-cancellation/prime-switch/LargePairBoundary.lean",
    "square-root-cancellation/prime-switch/EndpointSurplusBound.lean",
    "square-root-cancellation/hall-overlap/OverlappingHallCuts.lean",
    "square-root-cancellation/hall-overlap/HallOverlapExample.lean",
    "square-root-cancellation/hall-aggregate/Policy3BandHall.lean",
    "square-root-cancellation/hall-cell-transport/CellTransport.lean",
    "vernier-photon-hall/VernierPhoton.lean",
    "vernier-photon-hall/VernierHall.lean",
    "vernier-reverse-greedy/ReverseGreedyZero.lean",
]

SCRIPT = r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
git rev-parse HEAD
git -C .lake/packages/mathlib rev-parse HEAD
scratch=$(mktemp -d /tmp/fvlt-policy3-join.XXXXXXXX)
printf 'Nucleus scratch %s\n' "$scratch"
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
cd "$scratch"
tar -xf -
lean --version
base="https://raw.githubusercontent.com/hypatiaa/FVLT/$1/Lean/projects"
shift
for path in "$@"; do
    curl --retry 2 --connect-timeout 8 --max-time 40 -fsSL "$base/$path" -o "${path##*/}"
done
sha256sum ./*.lean
for path in "$@" ProposalLegal.lean; do
    unit="${path##*/}"
    unit="${unit%.lean}"
    echo "Build $unit"
    lean -j1 --trust=0 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
    leanchecker "$unit"
    echo "leanchecker PASS $unit"
done
"""

archive = io.BytesIO()
with tarfile.open(fileobj=archive, mode="w") as bundle:
    bundle.add(HERE / "ProposalLegal.lean", arcname="ProposalLegal.lean")

remote = "bash -c " + shlex.quote(SCRIPT) + " bash " + shlex.join([REVISION, *CHECKED_DEPS])
result = subprocess.run(["ssh", "-o", "BatchMode=yes", "-o", "StrictHostKeyChecking=yes",
                         "nucleus", remote], input=archive.getvalue(), stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
sys.stdout.buffer.write(result.stdout)
if not result.returncode:
    (HERE / "NUCLEUS_REPLAY.txt").write_bytes(result.stdout)
raise SystemExit(result.returncode)
