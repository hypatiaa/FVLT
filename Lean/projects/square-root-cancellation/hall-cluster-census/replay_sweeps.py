"""Certify pass/fail windows around three fresh unit-budget failures."""

import shlex
import subprocess
from pathlib import Path


HERE = Path(__file__).resolve().parent
BASE = (HERE.parents[3] / "tools/fvlt-fourier/"
        "rank_transport_policy3_base.cpp")
SCRIPT = r"""
set -euo pipefail
scratch="$(mktemp -d /tmp/fvlt-core-sweeps.XXXXXXXX)"
cd "$scratch"
cat > sweep.cpp
sha256sum sweep.cpp
g++ -O3 -std=c++20 sweep.cpp -o sweep
./sweep 4499936 4500064 1151 1000 16 both
./sweep 5000936 5001064 1151 1000 16 both
./sweep 49999488 50000512 1151 1000 256 both
./sweep 49999488 50000512 1250 1000 256 both
"""
with (HERE / "FAILURE-WINDOWS.tsv").open("wb") as log:
    proc = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o",
         "StrictHostKeyChecking=yes", "-o", "HostName=100.105.106.41", "-o",
         "HostKeyAlias=192.168.0.177", "nucleus", "bash -c " + shlex.quote(SCRIPT)],
        input=BASE.read_bytes(), stdout=log, check=False,
    )
raise SystemExit(proc.returncode)
