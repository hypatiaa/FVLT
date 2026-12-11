"""Replay the pinned handoff on Nucleus, optionally adding the local tick-zero module."""
import io
from pathlib import Path
import shlex
import subprocess
import sys
import tarfile

here = Path(__file__).resolve().parent
commit = "31721f19f0de8ca05c5269e29ccdcbf93ff6fbb7"
script = r"""
set -euo pipefail
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cd "$HOME/physlib"
test "$(git rev-parse HEAD)" = 9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
w=$(mktemp -d /tmp/vernier-hall-independent.XXXXXXXX)
export LEAN_PATH="$w:$(lake env printenv LEAN_PATH)"
cd "$w"
echo "Nucleus scratch $w"
lean --version
base="https://raw.githubusercontent.com/hypatiaa/FVLT/$1/Lean/projects/vernier-photon-hall"
for f in VernierPhoton.lean VernierHall.lean check_hall_edge.py NUCLEUS_HALL_REPLAY.txt; do
  curl --retry 2 --connect-timeout 8 --max-time 40 -fsSL "$base/$f" -o "$f"
done
grep -E '^[0-9a-f]{64}  .*\.lean$' NUCLEUS_HALL_REPLAY.txt | sha256sum -c -
if [[ "$2" == extra ]]; then tar -xf -; fi
for u in VernierPhoton VernierHall; do
  lean -j1 --trust=0 -DwarningAsError=true -o "$u.olean" "$u.lean"
  leanchecker "$u"
  echo "leanchecker PASS $u"
done
python3 -B check_hall_edge.py
if [[ "$2" == extra ]]; then
  sha256sum ReverseGreedyZero.lean
  lean -j1 --trust=0 -DwarningAsError=true -o ReverseGreedyZero.olean ReverseGreedyZero.lean
  leanchecker ReverseGreedyZero
  echo "leanchecker PASS ReverseGreedyZero"
fi
"""
extra = "--extra" in sys.argv
data = io.BytesIO()
if extra:
    with tarfile.open(fileobj=data, mode="w") as tar:
        tar.add(here / "ReverseGreedyZero.lean", arcname="ReverseGreedyZero.lean")
result = subprocess.run(["ssh","-o","BatchMode=yes","-o","StrictHostKeyChecking=yes","nucleus",
                         "bash -c "+shlex.quote(script)+" bash "+commit+" "+("extra" if extra else "base")],
                        input=data.getvalue(), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
sys.stdout.buffer.write(result.stdout)
if result.returncode == 0:
    (here / ("REVERSE_GREEDY_REPLAY.txt" if extra else "INDEPENDENT_REPLAY.txt")).write_bytes(result.stdout)
sys.exit(result.returncode)
