#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.34.1,'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:?Run under lake env in the pinned Mathlib checkout}"
mkdir "$out/FVLT"
modules=(Container Rendezvous ReferenceChoice MovingReference OracleGrid OracleContinuous)
for m in "${modules[@]}"; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$m.olean" "FVLT/$m.lean"
  echo "PASS compile FVLT.$m"
  echo "import FVLT.$m" >> "$out/Audit.lean"
done
for m in "${modules[@]}"; do
  ns=Address
  if [[ $m == Container ]]; then ns=Container; fi
  awk -v ns="$ns" '/^theorem / {print "#print axioms FVLT." ns "." $2}' "FVLT/$m.lean" >> "$out/Audit.lean"
done
lean -DautoImplicit=false -DwarningAsError=true "$out/Audit.lean" | tee "$out/log"
diff -u <(awk '/^#print/{print $3}' "$out/Audit.lean" | sort) <(grep -E 'depends on axioms|does not depend on any axioms' "$out/log" | cut -d "'" -f2 | sort)
if grep -E 'depends on axioms' "$out/log" |grep -Ev '\[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]$'; then exit 1; fi
echo "PASS all axiom reports"
for m in "${modules[@]}"; do
  leanchecker -v "FVLT.$m"
  echo "PASS replay FVLT.$m"
done
