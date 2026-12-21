#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?supply path to the configured Lean project}"
export PATH="$HOME/.elan/bin:$PATH"
lake env lean --version
git -C .lake/packages/mathlib rev-parse HEAD
for name in Boundary Normalization Interference; do
  (cd "$here" && sha256sum "$name.lean")
  log=$(lake env lean -j2 -DwarningAsError=true "$here/$name.lean") || { echo "$log"; exit 1; }
  echo "$log"
  expected=$(grep -c '^#print axioms ' "$here/$name.lean")
  actual=$(grep -Ec 'depends on axioms: \[propext, (Classical.choice, )?Quot.sound\]$' <<< "$log")
  test "$expected" -eq "$actual"
  echo "PASS $actual checks"
done
