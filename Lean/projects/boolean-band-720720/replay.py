"""Rebuild the fixed-shell Boolean face census on Nucleus."""
from pathlib import Path
import shlex
import subprocess
import sys

here = Path(__file__).resolve().parent
script = r"""
set -euo pipefail
w=$(mktemp -d /tmp/boolean-band-720720.XXXXXXXX)
cd "$w"
echo "Nucleus scratch $w"
cat > clip.cpp
g++ --version | head -1
sha256sum clip.cpp
g++ -Wall -Wextra -Werror -O3 -std=c++20 clip.cpp -o clip
nice -n 5 ./clip
"""
with (here/"NUCLEUS_CENSUS.txt").open("wb") as out:
    result = subprocess.run(["ssh","-o","BatchMode=yes","-o","StrictHostKeyChecking=yes",
                            "nucleus","bash -c "+shlex.quote(script)],
                           input=(here/"clip.cpp").read_bytes(),stdout=out)
sys.exit(result.returncode)
