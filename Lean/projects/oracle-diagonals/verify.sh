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
export LEAN_PATH="$out:${LEAN_PATH:?Run inside pinned Mathlib lake env}"
mods="Relative Realization Separation Jump Truth ArithmeticDegree"
for m in $mods; do
  lean -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/$m.olean" "FVLT/$m.lean"
  echo "COMPILED FVLT.$m"
done
for m in $mods; do
  leanchecker -v "FVLT.$m"
  echo "REPLAYED FVLT.$m"
done
lean -DautoImplicit=false -DwarningAsError=true Audit.lean | tee "$out/audit.log"
awk '/^theorem / {print "FVLT.Oracle." $2}' FVLT/*.lean | sort > "$out/expected"
cut -d "'" -f2 "$out/audit.log" | sort > "$out/observed"
diff -u "$out/expected" "$out/observed"
if grep -Ev "(depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$" "$out/audit.log"; then exit 1; fi
echo "PASS axiom coverage $(wc -l < "$out/expected")"
