#!/usr/bin/env bash
# Rebuild from the three sibling packages without a live hierarchy checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
arith="$here/../SCOUT_ORDINAL_ARITH_20261213"
base="$here/../SCOUT_HF_BASELINE_20261213/audit"
libs=${1:-"$HOME/oai_matmul_audit_20261125/clean/.lake/packages"}
libs=$(cd "$libs" && pwd)
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | grep -F 'version 4.34.1,'
git -C "$libs/mathlib" rev-parse HEAD | grep -Fx d13f23b723b8a846827a245b89c10fc7d3f11612
tmp=$(mktemp -d)
echo "$tmp"
cd "$tmp"
mkdir FVLT
cp "$base"/FVLT/*.lean "$arith"/FVLT/*.lean "$here"/FormulaFreeVars.lean "$here"/StageSemantics.lean FVLT/
cp "$here"/SectionCheck.lean .
sha256sum -c "$arith/BASELINE.sha256"
sha256sum -c "$arith/PATCH.sha256"
sha256sum -c - <<'EOF'
1b18e4967cc5f358b6337f6f22af67d5e0dca3682bd596974ae39ce1e2f8d81b  FVLT/FormulaFreeVars.lean
a7beb923e1c5f3cf298ce6dbb373855a607e7eda7db28c10d147d0074fed5ec5  FVLT/StageSemantics.lean
4f2f2a8a5ed2c87058b69ed74a314a0b95a3807b98131bb6b91027ee14910fb9  SectionCheck.lean
EOF
export LEAN_PATH="$tmp"
for p in "$libs"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
for u in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum DiagonalAgreement ProperContinuum NestedSpectrum SelectionHierarchy HierarchyGrowth ArithmeticSelections StageCut DiagonalClassification ConstructibleInitial BitArithmeticReduction PowerGraph BitArithmeticClosed OrdinalCodes OrdinalGraph OrdinalDomain HFRelation HFIteration HFArithmetic HFPurity FormulaFreeVars StageSemantics SectionCheck; do
  file=FVLT/$u
  if [[ $u == SectionCheck ]]; then file=$u; fi
  lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o "$file.olean" "$file.lean"
  case "$u" in
    FormulaFreeVars|StageSemantics|SectionCheck)
      leanchecker "${file//\//.}"
      echo "PASS $file";;
  esac
done
