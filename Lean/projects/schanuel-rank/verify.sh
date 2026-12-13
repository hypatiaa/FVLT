#!/usr/bin/env bash
# Usage: bash verify.sh /path/to/math/lean core|logs|full
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?Supply the lean directory in the openai/math checkout}"
rev=0a7d702ba75db81ba09de7600adeefcd637588c1
test "$(git rev-parse HEAD)" = "$rev" || { echo "Expected $rev" >&2; exit 1; }
git diff --quiet HEAD -- OAI lakefile.lean lake-manifest.json lean-toolchain || {
  echo "Tracked OpenAI source or build configuration differs from the pin" >&2; exit 1; }
case ${2:-core} in
  core) target=Shared.PrimeLogs; extra= ;;
  logs) target=MixedTate.NumericalPeriods; extra=FromLogs ;;
  full) target=Schanuel; extra=FromSchanuel ;;
  *) echo "Choose core, logs or full" >&2; exit 1 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lake build "OAI.NumberTheory.Transcendence.$target" Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis Mathlib.LinearAlgebra.Matrix.Rank
out=$(mktemp -d)
echo "Output directory $out"
mkdir -p "$out/FVLT"
for name in Rank Prime Interfaces Example CardinalRank CardinalPrime CardinalFinite $extra; do
  cp "$here/FVLT/$name.lean" "$out/FVLT/"
  lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean -DautoImplicit=false -o "FVLT/$2.olean" "FVLT/$2.lean"' _ "$out" "$name" 2>&1 | tee "$out/$name.log"
  grep -q 'depends on axioms' "$out/$name.log"
  if grep 'depends on axioms' "$out/$name.log" | grep -Fv '[propext, Classical.choice, Quot.sound]'; then
    echo "Inspect nonstandard axiom report or ordering" >&2; exit 1
  fi
done
for name in Rank Prime Interfaces Example CardinalRank CardinalPrime CardinalFinite $extra; do
  lake env bash -ec 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; LEAN_NUM_THREADS=1 leanchecker -v "FVLT.$2"' _ "$out" "$name"
done
