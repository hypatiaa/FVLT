"""Check the pinned Hall reselection Lean sources in dependency order."""

import argparse
import os
import re
import subprocess
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent
SOURCES = (
    PRIOR.parent / "farey-character-bridge/CrystalBridge.lean",
    PRIOR / "prime-switch/LargePairBoundary.lean",
    PRIOR / "prime-switch/EndpointSurplusBound.lean",
    PRIOR / "hall-overlap/OverlappingHallCuts.lean",
    PRIOR / "hall-overlap/HallOverlapExample.lean",
    PRIOR / "hall-aggregate/Policy3BandHall.lean",
    PRIOR / "hall-collars/ExclusiveSupply.lean",
    PRIOR / "hall-collars/CollarPrefix.lean",
    PRIOR / "hall-cluster-census/ClusterCollar.lean",
    PRIOR / "hall-cluster-census/DualHallCut.lean",
    HERE / "Reselection.lean",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hash-only", action="store_true")
    args = parser.parse_args()
    receipt = (HERE / "NUCLEUS_RESELECTION_LEAN.txt").read_text(encoding="utf-8")
    hashes = {name: digest for digest, name in re.findall(
        r"^([0-9a-f]{64})  \./(\w+\.lean)$", receipt, re.MULTILINE
    )}
    for source in SOURCES:
        if sha256(source.read_bytes()).hexdigest() != hashes[source.name]:
            raise ValueError(f"Source differs from the Nucleus receipt: {source}")
    print(f"Verified hashes for all {len(SOURCES)} Lean sources", flush=True)
    if args.hash_only:
        return
    with TemporaryDirectory(prefix="fvlt-hall-reselection-lean-") as scratch:
        build = Path(scratch)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, (scratch, env.get("LEAN_PATH"))))
        for source in SOURCES:
            copyfile(source, build / source.name)
            module = source.stem
            subprocess.run(
                ["lean", "-j1", "-DwarningAsError=true", "-o", f"{module}.olean", source.name],
                cwd=build, env=env, check=True,
            )
            subprocess.run(["leanchecker", module], cwd=build, env=env, check=True)
            print(f"leanchecker PASS {module}", flush=True)


if __name__ == "__main__":
    main()
