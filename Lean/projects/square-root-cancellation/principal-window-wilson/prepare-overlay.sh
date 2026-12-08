#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

upstream=${1:-"$HOME/alpoge_rh_audit_20261120/x/lean"}
principal=${2:-"$HOME/fvlt_principal_transfer_20261206.klv7XW"}
wilson_build=${3:-/tmp/fvlt-wilson-port.uns6o3}
reference=${4:-"$HOME/skel_allchi_compose_20261127"}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$PWD/artifacts:$(tr -d '\n\r' < "$reference/leanpath.txt")"

prefix=Development/AbelianVarietyTheory/Proofs
modules=(
    "$prefix/DivisorProofs/ConstantCoeffPIterateInvariantDerivationCoord"
    "$prefix/UnramifiedDepth/LeWeightOfCoeffPow"
    "$prefix/JetHarmonics/FormalGroupCocycleLthPowerCoboundaryModMaximal"
)
mkdir -p src artifacts
python3 - "$upstream/.lake/build/lib/lean" "${modules[@]}" <<'PY'
from pathlib import Path
import sys

original = Path(sys.argv[1]).resolve()
overlay = Path("artifacts")
patched = {Path(module) for module in sys.argv[2:]}
parents = {parent for module in patched for parent in module.parents}
for parent in sorted(parents, key=lambda path: (len(path.parts), path)):
    target = overlay / parent
    if target.is_symlink():
        if target.resolve() != original / parent:
            raise SystemExit(f"unexpected symbolic link: {target}")
        target.unlink()
    target.mkdir(exist_ok=True)
    for entry in (original / parent).iterdir():
        if parent / entry.name in parents or parent / entry.name.split(".")[0] in patched:
            continue
        link = overlay / parent / entry.name
        if not link.is_symlink() and not link.exists():
            link.symlink_to(entry, target_is_directory=entry.is_dir())
PY
cp "$wilson_build/WilsonMechanism.olean" artifacts/
cp "$wilson_build/WilsonMechanism.lean" src/
cp "$principal/"{FixedCharacterBand,PrincipalHost,PrincipalBand}.lean src/
python3 - "$upstream/src" "${modules[@]}" <<'PY'
from pathlib import Path
import sys

arguments = [
    ("rw [ZMod.wilsons_lemma]", "rw [WilsonMechanism.wilson_from_polygon p hp]"),
    ("h2, ZMod.wilsons_lemma,", "h2, WilsonMechanism.wilson_from_polygon l hl,"),
    ("ZMod.wilsons_lemma (m + 2)", "WilsonMechanism.wilson_from_polygon (m + 2) hl"),
]
for module, (old, new) in zip(sys.argv[2:], arguments, strict=True):
    original = Path(sys.argv[1], module + ".lean")
    patched = Path("src", module + ".lean")
    source = original.read_text()
    if source.count(old) != 1 or not source.startswith("import Mathlib\n"):
        raise SystemExit(f"unexpected Wilson consumer source: {original}")
    patched.parent.mkdir(parents=True, exist_ok=True)
    patched.write_text(source.replace("import Mathlib\n", "import Mathlib\nimport WilsonMechanism\n", 1)
                       .replace(old, new, 1))
PY
lean --version
git -C "$upstream/.lake/packages/mathlib" rev-parse HEAD
sha256sum src/{WilsonMechanism,FixedCharacterBand,PrincipalHost,PrincipalBand}.lean
: > WILSON_SUBSTITUTION.patch
# Preserve the upstream source's existing deprecated tactic rather than editing it.
for module in "${modules[@]}"; do
    sha256sum "$upstream/src/$module.lean" "src/$module.lean"
    diff -u --label "upstream/$module.lean" --label "variant/$module.lean" \
        "$upstream/src/$module.lean" "src/$module.lean" >> WILSON_SUBSTITUTION.patch || test "$?" -eq 1
    printf 'Building patched module %s\n' "$module"
    lean -j1 --trust=0 --tstack=400000 --root=src \
        -DmaxHeartbeats=4000000 -DmaxSynthPendingDepth=3 -DrelaxedAutoImplicit=false \
        -o "artifacts/$module.olean" "src/$module.lean"
    printf 'Patched Wilson consumer compile PASS %s\n' "$module"
done
