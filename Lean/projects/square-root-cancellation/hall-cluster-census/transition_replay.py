"""Run the frozen-cut radius transition with the existing native solver."""

import io
import shlex
import subprocess
import sys
import tarfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
MIXED = "--mixed" in sys.argv[1:]
SOURCE = "mixed.cpp" if MIXED else "transition.cpp"
RECEIPT = "NUCLEUS_MIXED.tsv" if MIXED else "NUCLEUS_TRANSITION.tsv"
BASE = (HERE.parents[3] / "tools/fvlt-fourier/"
        "rank_transport_policy3_base.cpp")
SCRIPT = r"""
set -euo pipefail
scratch="$(mktemp -d /tmp/fvlt-radius-transition.XXXXXXXX)"
cd "$scratch"
tar -xf -
printf 'scratch %s\n' "$scratch"
g++ --version | head -1
sha256sum ./*.cpp
g++ -O3 -std=c++20 SOURCE_FILE -o transition
./transition
""".replace("SOURCE_FILE", SOURCE)
archive = io.BytesIO()
with tarfile.open(fileobj=archive, mode="w") as bundle:
    for path in (HERE / SOURCE, BASE):
        bundle.add(path, arcname=path.name)
with (HERE / RECEIPT).open("wb") as log:
    result = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o",
         "StrictHostKeyChecking=yes", "-o", "HostName=100.105.106.41", "-o",
         "HostKeyAlias=192.168.0.177", "nucleus", "bash -c " + shlex.quote(SCRIPT)],
        input=archive.getvalue(), stdout=log, check=False,
    )
raise SystemExit(result.returncode)
