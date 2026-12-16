"""Check the nine public proof modules using a prepared Physlib checkout."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

MODULES = "Route ArithmeticWalk ExactFock FockCheck VernierPhoton Walker Branch Realize Evaluate".split()
PHYS = "9dca6d9983e26ee5c4f7d78fb76cc866ce4b37f0"
MATH = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"


def main():
    if len(sys.argv) != 2:
        raise SystemExit("Usage: python3 check_public.py PATH_TO_BUILT_PHYSLIB")
    root = Path(sys.argv[1]).resolve()
    here = Path(__file__).resolve().parent
    env = os.environ.copy()
    for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT"):
        env.pop(name, None)

    def output(directory, *args):
        return subprocess.check_output(args, cwd=directory, env=env, text=True).strip()

    for directory, rev in [(root, PHYS), (root / ".lake/packages/mathlib", MATH)]:
        if output(directory, "git", "rev-parse", "HEAD") != rev:
            raise SystemExit(f"Expected {directory.name} revision {rev}")
    paths = output(root, "lake", "env", sys.executable, "-c", "import os;print(os.environ['LEAN_PATH'])")
    paths = [str((root / p).resolve()) for p in paths.split(os.pathsep) if p]
    toolchain = Path(output(root, "lake", "env", "lean", "--print-prefix")) / "bin"
    if not paths or any(not Path(p).is_relative_to(root / ".lake") and
                        Path(p) != (toolchain.parent / "lib/lean").resolve() for p in paths):
        raise SystemExit("Unexpected Lake environment")
    version = output(root, toolchain / "lean", "--version")
    if "version 4.36.0," not in version:
        raise SystemExit(version)
    print(version, flush=True)
    hashes = {name: digest for digest, name in (line.split(None, 1) for line in
              (here / "SHA256SUMS").read_text(encoding="utf-8").splitlines() if line)}
    with tempfile.TemporaryDirectory(prefix="fvlt-public-") as tmp:
        work = Path(tmp)
        for m in MODULES:
            name = m + ".lean"
            src = (here / name).read_bytes()
            if hashlib.sha256(src).hexdigest() != hashes[name]:
                raise SystemExit("Source checksum mismatch: " + name)
            (work / name).write_bytes(src)
        env["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
        for m in MODULES:
            subprocess.run([toolchain / "lean", "-j1", "--trust=0", "-DwarningAsError=true",
                            "-o", m + ".olean", m + ".lean"], cwd=work, env=env, check=True)
            subprocess.run([toolchain / "leanchecker", m], cwd=work, env=env, check=True)
            print("leanchecker PASS", m, flush=True)


if __name__ == "__main__":
    main()
