"""Fresh compile, kernel replay, and public-axiom check for the gearbox cube."""
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
source = here / "GearboxGauss.lean"
packages = Path(os.environ.get("LEAN_PACKAGES", here.parent /
    "rule30_prize_research_2026_10_26/Rule30PrizeKit/.lake/packages"))
bin_dir = Path(os.environ.get("LEAN_BIN", Path.home() /
    ".elan/toolchains/leanprover--lean4---v4.35.0/bin"))
pin = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"],
                              text=True).strip()
assert pin == "56a005855ea17e0b0958f73ec801ae140b0a1679", pin
with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    shutil.copyfile(source, work / source.name)
    libs = [work, *packages.glob("*/.lake/build/lib/lean")]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)),
               PATH=str(bin_dir) + os.pathsep + os.environ["PATH"])

    def run(prog, *args):
        exe = bin_dir / (prog + (".exe" if os.name == "nt" else ""))
        result = subprocess.run([str(exe), *args], cwd=work, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        out = result.stdout.decode("utf-8", errors="replace")
        print(out, end="", flush=True)
        result.check_returncode()
        return out

    print("Mathlib", pin, flush=True)
    assert "4.35.0" in run("lean", "--version")
    run("lean", "-j2", "-DwarningAsError=true", "-o", "GearboxGauss.olean", source.name)
    run("leanchecker", "GearboxGauss")
    names = ["Ratioque.GearboxGauss." + n for n in
             ("tau_sq", "tau_sq_periodic", "gearbox_cube")]
    (work / "Audit.lean").write_text("import GearboxGauss\n" +
        "".join(f"#print axioms {name}\n" for name in names), encoding="utf-8")
    log = run("lean", "-j2", "Audit.lean")
    for name in names:
        m = re.search(rf"'{re.escape(name)}' depends on axioms: \[([^\]]*)\]", log)
        assert m and set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, name
    print("PASS G1 G2 G3", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
