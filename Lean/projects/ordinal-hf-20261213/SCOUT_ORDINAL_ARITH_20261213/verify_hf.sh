#!/usr/bin/env bash
# Run on Scout from the patch directory. Argument is the pinned baseline.
set -euo pipefail
cd "$(dirname "$0")"
base=${1:-"$HOME/prime-hierarchy-extension-20261213"}
export PATH=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH
export LEAN_NUM_THREADS=1
libs=$HOME/oai_matmul_audit_20261125/clean/.lake/packages
test "$(git -C "$libs/mathlib" rev-parse HEAD)" = d13f23b723b8a846827a245b89c10fc7d3f11612
lean --version
git -C "$libs/mathlib" rev-parse HEAD
out=$(mktemp -d /tmp/discipline-hf-release.XXXXXXXX)
echo "$out"
mkdir "$out/FVLT"
cp "$base"/FVLT/*.lean "$out/FVLT/"
cp BASELINE.sha256 "$out/"
(cd "$out" && sha256sum -c BASELINE.sha256)
sha256sum -c PATCH.sha256
cp FVLT/*.lean "$out/FVLT/"
cp AuditHF.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD"
for p in "$libs"/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
for u in PrimeCardinality SquarefreeCube PrimeBoundary FiniteObservation ObservationLimits BooleanGeneration BooleanPrime BooleanSpectrum DiagonalAgreement ProperContinuum NestedSpectrum SelectionHierarchy HierarchyGrowth ArithmeticSelections StageCut DiagonalClassification ConstructibleInitial BitArithmeticReduction PowerGraph BitArithmeticClosed OrdinalCodes OrdinalGraph OrdinalDomain HFRelation HFIteration HFArithmetic HFPurity; do
 lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o FVLT/$u.olean FVLT/$u.lean
 case "$u" in
   OrdinalDomain|HFRelation|HFIteration|HFArithmetic|HFPurity)
    leanchecker "FVLT.$u"
    echo "PASS FVLT.$u";;
 esac
done
lean --trust=0 -DautoImplicit=false -DwarningAsError=true AuditHF.lean | tee audit.log
python3 - <<'PY'
import pathlib,re
actual=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",pathlib.Path('audit.log').read_text())
expected=re.findall(r"^#print axioms (\S+)",pathlib.Path("AuditHF.lean").read_text(),re.M)
assert sorted(n.split('.')[-1] for n,a in actual)==sorted(expected)
assert all(set(a.replace(' ','').replace('\n','').split(',')) <= {'','Classical.choice','propext','Quot.sound'} for n,a in actual)
print('PASS',len(actual),'audited theorems')
PY
