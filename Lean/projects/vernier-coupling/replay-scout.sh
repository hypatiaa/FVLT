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
sha256sum CrystalBridge.lean ThreeToothVernierBridge.lean VernierPairingDirac.lean VernierCouplingBridge.lean
"$tc/lean" -j1 -DwarningAsError=true -o CrystalBridge.olean CrystalBridge.lean
"$tc/lean" -j1 -DwarningAsError=true -o ThreeToothVernierBridge.olean ThreeToothVernierBridge.lean
"$tc/lean" -j1 -DwarningAsError=true -o VernierPairingDirac.olean VernierPairingDirac.lean
"$tc/lean" -j1 -DwarningAsError=true -o VernierCouplingBridge.olean VernierCouplingBridge.lean
"$tc/leanchecker" --verbose CrystalBridge ThreeToothVernierBridge VernierPairingDirac VernierCouplingBridge
printf '%s\n' "PASS Vernier coupling bridge source, axioms, and kernel replay"
