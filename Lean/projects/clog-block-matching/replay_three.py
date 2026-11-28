"""Build and kernel-check the new files against the pinned Nucleus libraries."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

home = Path.home()
pkg = home / "rule30_prize_research_2026_10_26/Rule30PrizeKit/.lake/packages"
bin_dir = home / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"
pin = subprocess.check_output(["git", "-C", pkg / "mathlib", "rev-parse", "HEAD"], text=True).strip()
assert pin == "56a005855ea17e0b0958f73ec801ae140b0a1679"
source = Path(__file__).resolve().parent
libraries = [Path(p) for p in os.environ["PREFIX21_LEAN_LIBRARIES"].split(os.pathsep)]
print("Mathlib", pin, flush=True)
with tempfile.TemporaryDirectory() as directory:
    work = Path(directory)
    env = dict(os.environ, PATH=str(bin_dir) + ":" + os.environ["PATH"],
               LEAN_PATH=":".join(map(str, [work, *libraries, *pkg.glob("*/.lake/build/lib/lean")])))
    def run(*args):
        result = subprocess.run(args, cwd=work, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout
    run("lean", "--version")
    for name in sys.argv[1:] or ["OddModThree", "ThreeAnalytic", "ThreeSlope", "ThreeZeroFree", "ThreeRegion", "ThreeReciprocal", "ThreeRectangle", "ThreeEstimate"]:
        f = work / (name + ".lean")
        src = source / f.name
        if not src.exists() and name in ("OddModThree", "ThreeAnalytic"):
            src = source.parent / "MOD3_ODD_PREFIX_20261128" / f.name
        f.write_bytes(src.read_bytes())
        run("lean", "-j2", "-DwarningAsError=true", "-o", name + ".olean", f.name)
        run("leanchecker", name)
        names = re.findall(r"^theorem (\w+)", f.read_text(), re.M)
        assert names
        (work / "Audit.lean").write_text("import " + name + "\n" + "\n".join(
            "#print axioms AtlasLog." + n for n in names))
        log = run("lean", "Audit.lean")
        for n in names:
            match = re.search(r"'AtlasLog\." + n + r"' depends on axioms: \[([^\]]*)\]", log)
            assert match and set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        print("PASS", name, len(names), hashlib.sha256(f.read_bytes()).hexdigest(), flush=True)
