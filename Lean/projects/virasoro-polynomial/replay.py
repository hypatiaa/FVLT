"""Rebuild the pinned readout package and kernel-replay the all-polynomial extension."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--packages", required=True, type=Path)
parser.add_argument("--base", required=True, type=Path)
parser.add_argument("--build-dir", type=Path, default=root / ".build")
args = parser.parse_args()
packages, base, build = (p.resolve() for p in (args.packages, args.base, args.build_dir))
modules = ("PolynomialModes", "ModeCCR", "SignedCCR", "ModeSpectator", "ModeVacuum",
           "FullBracket", "VirasoroPolynomial", "PolynomialCompression")
receipt = (base / "REPLAY.txt").read_text(encoding="utf-8")
base_pins = re.findall(r"^([0-9a-f]{64}) (\w+\.lean)$", receipt, re.M)
if len(base_pins) != 6:
    raise SystemExit("Expected six source pins in the base receipt")
for digest, filename in base_pins:
    if hashlib.sha256((base / filename).read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Unexpected base source: {filename}")
subprocess.run([sys.executable, base / "replay.py", "--packages", packages, "--build-dir", build],
               check=True)
lean = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin" / (
    "lean.exe" if os.name == "nt" else "lean")
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (
    build, *packages.glob("*/.lake/build/lib/lean")))))
env["PATH"] = str(lean.parent) + os.pathsep + env.get("PATH", "")

def run(*arguments):
    result = subprocess.run([lean, "-j1", *arguments], cwd=root, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout

for module in modules:
    source = root / (module + ".lean")
    print(hashlib.sha256(source.read_bytes()).hexdigest(), source.name, flush=True)
    run("-DwarningAsError=true", "-o", build / (module + ".olean"), source.name)
audit = root / "PolynomialAudit.lean"
expected = set(re.findall(r"^#print axioms (\S+)$", audit.read_text("utf-8"), re.M))
out = run("-DwarningAsError=true", audit.name)
found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out, re.M)
if not expected or {n for n, _ in found} != expected:
    raise SystemExit("Incomplete polynomial axiom audit")
for name, deps in found:
    if {a.strip() for a in deps.split(",")} - {"", "propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"Unexpected axiom in {name}: {deps}")
print(f"Polynomial axiom audit PASS {len(expected)}", flush=True)
out = run("--run", build / "KernelReplay.lean", *modules)
if re.findall(r"^Kernel replay PASS (\w+)$", out, re.M) != list(modules):
    raise SystemExit("Incomplete polynomial kernel replay")
