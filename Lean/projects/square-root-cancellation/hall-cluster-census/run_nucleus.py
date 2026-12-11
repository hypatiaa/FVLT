"""Run the finite census against the pinned native policy-3 sources."""

import io
import shlex
import subprocess
import sys
import tarfile
from pathlib import Path


HERE = Path(__file__).resolve().parent
TOOLS = (HERE.parents[3] / "tools/fvlt-fourier")
CONTROLS = "--controls" in sys.argv[2:]
MAIN = "radius_controls.cpp" if CONTROLS else "census.cpp"
SOURCES = [HERE / MAIN, TOOLS / "rank_transport_policy3_base.cpp"]
if not CONTROLS:
    SOURCES.append(TOOLS / "rank_transport_policy3_point.cpp")
POINTS = [int(x) for x in sys.argv[2:] if x != "--controls"]
if not POINTS or any(x < 1 or x > 500_000_000 for x in POINTS):
    raise SystemExit("Usage: run_nucleus.py RECEIPT X [X ...], with 1 <= X <= 500000000")

SCRIPT = r"""
set -euo pipefail
scratch="$(mktemp -d /tmp/fvlt-core-census.XXXXXXXX)"
cd "$scratch"
tar -xf -
printf 'scratch %s\n' "$scratch"
g++ --version | head -1
sha256sum ./*.cpp
g++ -O3 -std=c++20 SOURCE_FILE -o census
./census "$@"
""".replace("SOURCE_FILE", MAIN)
archive = io.BytesIO()
with tarfile.open(fileobj=archive, mode="w") as bundle:
    for path in SOURCES:
        if path.name == "rank_transport_policy3_point.cpp":
            # Keep the solver and certificate unchanged. Rename its standalone
            # entry point so the census can invoke the same solver directly.
            source = path.read_bytes()
            entry = b"int main(int argc,char** argv) {"
            assert source.count(entry) == 1
            patched = source.replace(entry, b"int policy3_point_main(int argc,char** argv) {")
            info = tarfile.TarInfo(path.name)
            info.size = len(patched)
            bundle.addfile(info, io.BytesIO(patched))
        else:
            bundle.add(path, arcname=path.name)
command = "bash -c " + shlex.quote(SCRIPT) + " bash " + shlex.join(map(str, POINTS))
receipt = HERE / sys.argv[1]
with receipt.open("wb") as output:
    result = subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o",
         "StrictHostKeyChecking=yes", "-o", "HostName=100.105.106.41", "-o",
         "HostKeyAlias=192.168.0.177", "nucleus", command],
        input=archive.getvalue(), stdout=output, check=False,
    )
raise SystemExit(result.returncode)
