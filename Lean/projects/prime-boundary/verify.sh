#!/usr/bin/env bash
# Run under lake env for the pinned Mathlib, or with the same LEAN_PATH set.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.34.1,'
export LEAN_NUM_THREADS=1
out=$(mktemp -d)
echo "Build directory $out"
mkdir "$out/FVLT"
export LEAN_PATH="$out:${LEAN_PATH:?Run under lake env in the pinned Mathlib checkout}"
for f in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$f.olean" "FVLT/$f.lean" | tee "$out/$f.log"
  grep -q 'depends on axioms' "$out/$f.log"
  if grep 'depends on axioms' "$out/$f.log" | grep -Ev '\[propext, Classical.choice(, Quot.sound)?\]$'; then
    echo 'Unexpected axiom report' >&2
    exit 1
  fi
done
for f in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum; do
  leanchecker -v "FVLT.$f"
  echo "PASS FVLT.$f"
done
