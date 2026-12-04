"""Build and kernel-replay the FVLT Virasoro readout on the pinned Mathlib."""

import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
FOCK_CHECK = "4fcff5c36d83b4b0168b40efe3bf16c541adf215464ef0946065f4b0fe2b5319"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packages", type=Path, required=True,
                        help="built Lake package directory with the pinned Mathlib checkout")
    parser.add_argument("--build-dir", type=Path, default=ROOT / ".build")
    parser.add_argument("--audit-only", action="store_true",
                        help="check existing compiled modules")
    args = parser.parse_args()
    packages, build = args.packages.resolve(), args.build_dir.resolve()
    build.mkdir(parents=True, exist_ok=True)
    bin_dir = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0/bin"
    env = dict(os.environ)
    env["PATH"] = os.pathsep.join((str(bin_dir), env.get("PATH", "")))
    env["LEAN_PATH"] = os.pathsep.join(map(str, (build, *packages.glob("*/.lake/build/lib/lean"))))
    exe_suffix = ".exe" if os.name == "nt" else ""
    pin = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"],
                                  text=True).strip()
    assert pin == MATHLIB, pin

    def run(tool, *argv):
        command = [bin_dir / (tool + exe_suffix), *argv]
        for attempt in range(3):
            p = subprocess.run(command, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, encoding="utf-8")
            if not p.returncode or ".olean.private" not in p.stdout or attempt == 2:
                break
            print("Retrying after a Lean private-region read error", flush=True)
        if p.stdout:
            print(p.stdout.rstrip(), flush=True)
        p.check_returncode()
        return p.stdout

    run("lean", "--version")
    print("Mathlib", MATHLIB, flush=True)
    modules = ("FockCheck", "ConductorReadout", "VacuumCharge", "VacuumOperators",
               "VirasoroVacuumBridge", "ReadoutExamples")
    for name in modules:
        src = ROOT / (name + ".lean")
        digest = sha256(src.read_bytes()).hexdigest()
        if name == "FockCheck":
            assert digest == FOCK_CHECK
        print(digest, src.name, flush=True)
        out_path = build / (name + ".olean")
        if args.audit_only:
            assert out_path.stat().st_mtime_ns >= src.stat().st_mtime_ns, name
        else:
            run("lean", "-j1", "-DwarningAsError=true", "-o", str(out_path), src.name)
    terms = (ROOT / "Audit.lean").read_text("utf-8")
    expected = set(re.findall(r"^#print axioms (\S+)", terms, re.M))
    assert expected
    out = run("lean", "-j1", "-DwarningAsError=true", "Audit.lean")
    found = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
                       out, re.M)
    assert {name for name, _ in found} == expected
    for name, deps in found:
        assert {a.strip() for a in deps.split(",") if a.strip()} <= AXIOMS, name
    print(f"Axiom audit PASS {len(found)}", flush=True)
    checker = (bin_dir.parent / "src/lean/LeanChecker.lean").read_text("utf-8")
    driver = build / "KernelReplay.lean"
    driver.write_text(checker[:checker.index("unsafe def replayFromFresh")] + """
unsafe def main (modules : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for name in modules do
    replayFromImports name.toName
    IO.println s!"Kernel replay PASS {name}"
""", encoding="utf-8", newline="\n")
    replay = run("lean", "-j1", "--run", str(driver), *modules)
    assert re.findall(r"^Kernel replay PASS (\w+)$", replay, re.M) == list(modules)


if __name__ == "__main__":
    main()
