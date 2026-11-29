"""Compile and replay the rosette modules using the pinned, prebuilt dependencies.

python3 replay.py --lake-root PATH_TO_V36 --verified DIR_WITH_VERIFIED_OLEAN
    --verified-source PATH_TO_VERIFIED_LEAN [--fresh]
Use Lean 4.35.0's lean and leanchecker on PATH. The numerical shards are serial.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake-root", required=True, type=Path)
    parser.add_argument("--verified", required=True, type=Path)
    parser.add_argument("--verified-source", required=True, type=Path)
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    packages = args.lake_root.resolve() / ".lake" / "packages"
    verified = args.verified.resolve()
    version = subprocess.check_output(["lean", "--version"], text=True)
    if "version 4.35.0" not in version:
        raise RuntimeError(version)
    head = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
    if head != "56a005855ea17e0b0958f73ec801ae140b0a1679":
        raise RuntimeError(f"Unexpected Mathlib pin {head}")
    digest = hashlib.sha256(args.verified_source.read_bytes()).hexdigest()
    if digest != "297cc74563e151ea7bdf7732a6bd2da0898e6444b890e2a5754c30881084b536":
        raise RuntimeError(f"Unexpected Verified.lean source {digest}")
    if not (verified / "Verified.olean").is_file():
        raise RuntimeError("Missing prebuilt Verified.olean")
    files = {p.stem: p for p in source.glob("*.lean")}
    ordered = []
    visiting = set()

    def visit(name):
        if name in ordered:
            return
        if name in visiting:
            raise RuntimeError(f"Cyclic import at {name}")
        visiting.add(name)
        for dep in re.findall(r"^import (\w+)", files[name].read_text(encoding="utf-8-sig"), re.M):
            if dep in files:
                visit(dep)
        visiting.remove(name)
        ordered.append(name)

    for name in sorted(files):
        visit(name)
    with tempfile.TemporaryDirectory(prefix="rosette-lean-") as tmp:
        build = Path(tmp)
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [build, verified, *packages.glob("*/.lake/build/lib/lean")]))
        for name in ordered:
            subprocess.run(["lean", "-j1", "-o", build / f"{name}.olean",
                            files[name].name], cwd=source, env=env, check=True)
            subprocess.run(["leanchecker", name], cwd=build, env=env, check=True)
            print(f"PASS {name}", flush=True)
        if args.fresh:
            subprocess.run(["leanchecker", "--fresh", "RosettePackage"], cwd=build, env=env, check=True)
            print("PASS fresh combined closure", flush=True)


if __name__ == "__main__":
    main()
