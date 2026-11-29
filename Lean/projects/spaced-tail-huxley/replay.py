"""Replay the complete spaced-tail package against the pinned Mathlib installation.

python3 replay.py                         # use any available byte-pinned history
python3 replay.py --from-source           # rebuild every project predecessor
python3 replay.py --list                  # list the selected build and its input files

Set LEAN_PACKAGES to the directory containing mathlib and the other Lake packages,
LEAN_BIN to the Lean executable or its directory, and PREFIX21_LEAN_LIBRARIES to an optional
colon-separated list of directories with historical objects. Set PROJECT_SOURCES
to additional source roots when placing the projects outside their published tree.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
CURRENT = ("Gram", "Localization", "LogKernel", "Mass", "Sixth", "DyadicKernel", "CloseTail")
REQUIRE = {"AtlasLog.Huxley.uniform_spaced_tail", "AtlasLog.Huxley.equal_mixed_moment"}
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pins(path):
    return {name: sha for sha, name in (line.split() for line in path.read_text().splitlines())}


def paths(key):
    return [Path(p).expanduser().resolve() for p in os.environ.get(key, "").split(os.pathsep) if p]


def rel(module, suffix):
    return Path(*module.split(".")).with_suffix(suffix)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--from-source", action="store_true")
    parser.add_argument("--list", action="store_true")
    args = parser.parse_args()
    sibling = ROOT.parent
    projects = [sibling, sibling / "FVLT_PAGES_HOME_20261127/public-checkout/Lean/projects"]
    source_roots = [ROOT, ROOT / "predecessors", ROOT / "vendor/salt",
                    *paths("PROJECT_SOURCES")]
    for project in projects:
        source_roots.extend(project / s for s in ("clog-block-matching", "farey-character-bridge",
                            "arithmetic-fourier-rh/fragments", "arithmetic-fourier-rh"))
    source_roots.extend(sibling / s for s in ("PART_I_COMPARISON12_20261128",
                        "LOWER_EDGE12_TRILINEAR_20261128", "MIXED_MOMENT_EQUAL_20261128"))
    source_pins = pins(ROOT / "PREDECESSORS.sha256")
    salt_root = ROOT / "vendor/salt"
    for name, expected in pins(salt_root / "SHA256SUMS").items():
        if digest(salt_root / name) != expected:
            raise ValueError(f"SALT source mismatch: {name}")
        source_pins[name] = expected
    object_pins = pins(ROOT / "NUCLEUS_BASELINE.sha256")
    object_roots = paths("PREFIX21_LEAN_LIBRARIES")
    for p in projects:
        for d in (p / "clog-block-matching", p / "clog-block-matching/.lake/build/lib/lean"):
            if (d / "ProductEstimate.olean").is_file():
                object_roots.append(d)
    source_roots.extend(object_roots)
    objects = {}
    if not args.from_source:
        for name, expected in object_pins.items():
            first = next((d / name for d in object_roots if (d / name).is_file()), None)
            if first and digest(first) == expected:
                objects[Path(name).stem] = first
    # A complete historical cache avoids rebuilding the published matching
    # project. With only the analytic substrate, compile those 34 sources too.
    if len(objects) != len(object_pins):
        upstream = {Path(name).stem for name in pins(ROOT / "ANALYTIC_SOURCES.sha256")}
        objects = {name: path for name, path in objects.items() if name in upstream}
        if set(objects) != upstream:
            objects.clear()
    source_pins.update(pins(ROOT / "ANALYTIC_SOURCES.sha256"))
    selected = {}
    def visit(module):
        if module in selected or module in objects:
            return
        name = rel(module, ".lean").as_posix()
        expected = source_pins.get(name)
        path = next((d / name for d in source_roots if (d / name).is_file()
                     and (not expected or digest(d / name) == expected)), None)
        if path is None:
            raise FileNotFoundError(f"Missing matching source for {module} ({expected or 'new module'})")
        for dep in re.findall(r"^(?:public )?import\s+([\w.]+)", path.read_text(encoding="utf8"), re.M):
            if dep.split(".")[0] not in {"Mathlib", "Lean", "Std", "Aesop", "Batteries", "Init"}:
                visit(dep)
        selected[module] = path

    for module in (*CURRENT, "GridMixed"):
        visit(module)
    print(f"Historical objects verified by SHA256: {len(objects)}", flush=True)
    print(f"Fresh source modules: {len(selected)}", flush=True)
    if args.list:
        for module, path in selected.items():
            print(module, path)
        return
    packages = Path(os.environ.get("LEAN_PACKAGES", Path.cwd() / ".lake/packages")).resolve()
    if not (packages / "mathlib").is_dir():
        raise ValueError("Set LEAN_PACKAGES to the directory containing your built mathlib checkout")
    binaries = Path(os.environ.get("LEAN_BIN", Path.home() /
                    ".elan/toolchains/leanprover--lean4---v4.35.0/bin")).resolve()
    if binaries.is_file():
        binaries = binaries.parent
    commit = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"],
                                     text=True).strip()
    if commit != MATHLIB:
        raise ValueError(f"Unexpected Mathlib revision {commit}")
    print("Mathlib", commit, flush=True)
    with tempfile.TemporaryDirectory(prefix="spaced-tail-replay-") as tmp:
        work = Path(tmp)
        # Isolate selected objects from arbitrary extra modules in historical
        # library directories. All packet and SALT modules must build afresh.
        cache = work / "pinned"
        cache.mkdir()
        for module, path in objects.items():
            (cache / path.name).symlink_to(path)
        libraries = [work, cache, *sorted(packages.glob("*/.lake/build/lib/lean"))]
        env = dict(os.environ, PATH=str(binaries) + os.pathsep + os.environ["PATH"],
                   LEAN_PATH=os.pathsep.join(map(str, libraries)))
        def run(*command):
            process = subprocess.run(command, cwd=work, env=env, text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(process.stdout, end="", flush=True)
            process.check_returncode()
            return process.stdout
        if "version 4.35.0," not in run("lean", "--version"):
            raise ValueError("Expected Lean 4.35.0")
        proofs = []
        for module, path in selected.items():
            target = rel(module, ".lean")
            (work / target).parent.mkdir(parents=True, exist_ok=True)
            (work / target).write_bytes(path.read_bytes())
            flags = ["-DwarningAsError=true"] if module in CURRENT else []
            run("lean", "-j1", *flags, "-o", target.with_suffix(".olean"), target)
            run("leanchecker", module)
            print("PASS", module, digest(path), flush=True)
            if module in CURRENT:
                src = path.read_text(encoding="utf8")
                ns = re.search(r"^namespace ([\w.]+)", src, re.M).group(1)
                names = re.findall(r"^(?:theorem|lemma) (\w+)", src, re.M)
                if not names:
                    raise ValueError(f"No public theorems found in {module}")
                proofs.extend(f"{ns}.{name}" for name in names)
        if not REQUIRE <= set(proofs) or len(set(proofs)) != len(proofs):
            raise ValueError("Missing final result or duplicate theorem")
        (work / "KernelAudit.lean").write_bytes((ROOT / "KernelAudit.lean").read_bytes())
        run("lean", "-j1", "KernelAudit.lean")
        (work / "Audit.lean").write_text("\n".join("import " + n for n in CURRENT) + "\n" +
                        "\n".join("#print axioms " + n for n in proofs), encoding="utf8")
        audit = run("lean", "-j1", "Audit.lean")
        for name in proofs:
            match = re.search(r"^'" + re.escape(name) +
                              r"' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",
                              audit, re.M)
            if not match or (match[2] and not set(match[2].split(", ")) <= ALLOWED):
                raise ValueError(f"Unexpected transitive axioms: {name}")
        print(f"PASS kernel-checked {len(selected)} modules and audited {len(proofs)} new theorems.",
              flush=True)


if __name__ == "__main__":
    main()
