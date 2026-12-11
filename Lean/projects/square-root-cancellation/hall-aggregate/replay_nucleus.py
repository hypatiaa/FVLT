import io
import shlex
import subprocess
import tarfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
HALL = ROOT / "WALSH_FACE_HALL_TRANSFER_20261211"
PRIME = HALL / "fvlt-publication/Lean/projects/square-root-cancellation/prime-switch"
SOURCES = [
    ROOT / "RH_AND_ALLCHI_CRYSTAL_BRIDGE_LEAN_v0_1_20261127/CrystalBridge.lean",
    PRIME / "LargePairBoundary.lean",
    PRIME / "EndpointSurplusBound.lean",
    HALL / "OverlappingHallCuts.lean",
    HALL / "HallOverlapExample.lean",
    HERE / "Policy3BandHall.lean",
]
SCRIPT = r"""
set -euo pipefail
base=/home/saphir/r5_certified_height_20261201.WKnxEb/zeta
mathlib="$(git -C "$base/.lake/packages/mathlib" rev-parse HEAD)"
test "$mathlib" = 56a005855ea17e0b0958f73ec801ae140b0a1679
export PATH="/home/saphir/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
scratch="$(mktemp -d /tmp/fvlt-policy3-hall.XXXXXXXX)"
cd "$scratch"
tar -xf -
export LEAN_PATH="$scratch:$(printf '%s\n' "$base"/.lake/packages/*/.lake/build/lib/lean | paste -sd:)"
echo "Nucleus scratch: $scratch"
lean --version
echo "Mathlib $mathlib"
for unit in "$@"; do
  lean -j1 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
  leanchecker "$unit"
  echo "leanchecker PASS $unit"
done
sha256sum ./*.lean
"""

if __name__ == "__main__":
    archive = io.BytesIO()
    with tarfile.open(fileobj=archive, mode="w") as tar:
        for path in SOURCES:
            tar.add(path, arcname=path.name)
    command = "bash -c " + shlex.quote(SCRIPT) + " bash " + shlex.join(p.stem for p in SOURCES)
    raise SystemExit(subprocess.run(
        ["ssh", "-o", "BatchMode=yes", "-o", "ConnectTimeout=8", "-o", "StrictHostKeyChecking=yes",
         "-o", "HostName=100.105.106.41", "-o", "HostKeyAlias=192.168.0.177", "nucleus", command],
        input=archive.getvalue(),
        check=False,
    ).returncode)
