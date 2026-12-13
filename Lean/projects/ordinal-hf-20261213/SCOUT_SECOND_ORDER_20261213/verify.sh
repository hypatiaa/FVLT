#!/usr/bin/env bash
# Rebuild 34 modules and audit 275 results from the assembled checkout.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.34.1,'
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
out=$(mktemp -d)
echo "Build directory $out"
mkdir "$out/FVLT"
export LEAN_PATH="$out:${LEAN_PATH:?Run under lake env in the pinned Mathlib checkout}"
original=(PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum DiagonalAgreement ProperContinuum NestedSpectrum SelectionHierarchy HierarchyGrowth ArithmeticSelections StageCut)
extension=(DiagonalClassification ConstructibleInitial BitArithmeticReduction PowerGraph BitArithmeticClosed OrdinalCodes OrdinalGraph)
discipline=(OrdinalDomain HFRelation HFIteration HFArithmetic HFPurity)
transfer=(FormulaFreeVars StageSemantics PrimeStage FiniteStages TransferAPI RelativeStage SecondOrderStage)
for f in "${original[@]}" "${extension[@]}" "${discipline[@]}" "${transfer[@]}"; do
  lean -t 0 -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$f.olean" "FVLT/$f.lean" | tee "$out/$f.log"
done
for f in "${original[@]}" "${extension[@]}" "${discipline[@]}" "${transfer[@]}"; do
  leanchecker -v "FVLT.$f"
  echo "PASS FVLT.$f"
done
lean -t 0 -DautoImplicit=false -DwarningAsError=true Audit.lean | tee "$out/audit.log"
lean -t 0 -DautoImplicit=false -DwarningAsError=true AuditExtension.lean | tee "$out/audit-extension.log"
for f in "${original[@]}"; do
  awk '/^(@\[[^]]*\] )?(theorem|lemma) /{if ($1 ~ /^@/) print $3; else print $2}' "FVLT/$f.lean"
done | sort > "$out/expected-original"
for f in "${extension[@]}" "${discipline[@]}" "${transfer[@]}"; do
  awk '/^(@\[[^]]*\] )?(theorem|lemma) /{if ($1 ~ /^@/) print $3; else print $2}' "FVLT/$f.lean"
done | sort > "$out/expected-extension"
grep -E 'depends on axioms|does not depend' "$out/audit.log" | cut -d "'" -f2 | sed 's/.*\.//' | sort > "$out/observed-original"
grep -E 'depends on axioms|does not depend' "$out/audit-extension.log" | cut -d "'" -f2 | sed 's/.*\.//' | sort > "$out/observed-extension"
diff -u "$out/expected-original" "$out/observed-original"
diff -u "$out/expected-extension" "$out/observed-extension"
normalize_axioms() {
  awk '
    {
      buf = (buf == "" ? $0 : buf " " $0)
      if (buf ~ /depends on axioms: \[.*\]$/ || buf ~ /does not depend on any axioms$/) {
        gsub(/  +/, " ", buf)
        print buf
        buf = ""
      }
    }
    END { if (buf != "") print buf }
  ' "$1"
}
normalize_axioms "$out/audit.log" > "$out/audit-flat.log"
normalize_axioms "$out/audit-extension.log" > "$out/audit-extension-flat.log"
if grep -Ev '(depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$' "$out/audit-flat.log" "$out/audit-extension-flat.log"; then
  exit 1
fi
if grep -nE '\b(sorry|admit)\b|^[[:space:]]*axiom\b' FVLT/DiagonalClassification.lean FVLT/ConstructibleInitial.lean FVLT/BitArithmeticReduction.lean FVLT/PowerGraph.lean FVLT/BitArithmeticClosed.lean FVLT/OrdinalCodes.lean FVLT/OrdinalGraph.lean FVLT/OrdinalDomain.lean FVLT/HFRelation.lean FVLT/HFIteration.lean FVLT/HFArithmetic.lean FVLT/HFPurity.lean FVLT/FormulaFreeVars.lean FVLT/StageSemantics.lean FVLT/PrimeStage.lean FVLT/FiniteStages.lean FVLT/TransferAPI.lean FVLT/RelativeStage.lean FVLT/SecondOrderStage.lean AuditExtension.lean; then
  echo "Placeholder or new axiom found" >&2
  exit 1
fi
echo "PASS axiom coverage $(wc -l < "$out/expected-original") original + $(wc -l < "$out/expected-extension") extension results"
