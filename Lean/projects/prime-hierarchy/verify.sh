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
for f in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum DiagonalAgreement ProperContinuum NestedSpectrum SelectionHierarchy HierarchyGrowth ArithmeticSelections StageCut DiagonalSpectrum; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$f.olean" "FVLT/$f.lean" | tee "$out/$f.log"
done
for f in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum DiagonalAgreement ProperContinuum NestedSpectrum SelectionHierarchy HierarchyGrowth ArithmeticSelections StageCut DiagonalSpectrum; do
  leanchecker -v "FVLT.$f"
  echo "PASS FVLT.$f"
done
lean -DautoImplicit=false -DwarningAsError=true Audit.lean | tee "$out/audit.log"
awk '/^(theorem|lemma) /{print $2}' FVLT/*.lean | sort > "$out/expected"
grep -E 'depends on axioms|does not depend' "$out/audit.log" | cut -d "'" -f2 | sed 's/.*\.//' | sort > "$out/observed"
diff -u "$out/expected" "$out/observed"
if grep -Ev '(depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$' "$out/audit.log"; then exit 1; fi
echo "PASS axiom coverage $(wc -l < "$out/expected")"
