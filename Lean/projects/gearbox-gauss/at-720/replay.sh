#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$HOME/rule30_theorem_library/v36"
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
export PATH="$tc:$PATH"
export LEAN_PATH="$PWD:$root/.lake/build/lib/lean"
for package in "$root"/.lake/packages/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
"$tc/lean" --version
git -C "$root/.lake/packages/mathlib" rev-parse HEAD
sha256sum GearboxGauss.lean GearboxGauss720.lean GearboxWeyl720.lean
"$tc/lean" -j1 -DwarningAsError=true -o GearboxGauss.olean GearboxGauss.lean
"$tc/lean" -j1 -DwarningAsError=true -o GearboxGauss720.olean GearboxGauss720.lean
"$tc/lean" -j1 -DwarningAsError=true -o GearboxWeyl720.olean GearboxWeyl720.lean
"$tc/leanchecker" --verbose GearboxGauss GearboxGauss720 GearboxWeyl720
printf '%s\n' "PASS Gearbox Gauss and Weyl 720 source, axioms, and kernel replay"
