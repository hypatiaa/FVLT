#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -q 'version 4.34.1,'
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
out=$(mktemp -d)
mkdir "$out/FVLT"
cp "${1:?supply previous Scout comparison build}"/FVLT/*.olean "$out/FVLT/"
export LEAN_PATH="$out:${LEAN_PATH:?use lake env}"
if grep -nE '\b(sorry|admit|unsafe)\b|^[[:space:]]*axiom\b' FVLT/RawBridge.lean AuditRaw.lean; then exit 1; fi
lean -t 0 -DautoImplicit=false -DwarningAsError=true -o "$out/FVLT/RawBridge.olean" FVLT/RawBridge.lean
leanchecker -v FVLT.RawBridge
echo 'PASS FVLT.RawBridge'
lean -t 0 -DautoImplicit=false -DwarningAsError=true AuditRaw.lean | tee "$out/axioms.log"
grep -E 'depends on axioms|does not depend' "$out/axioms.log" | cut -d "'" -f2 | sed 's/.*\.//' | sort > "$out/seen"
awk '/^(lemma|theorem) / {print $2}' FVLT/RawBridge.lean | sort > "$out/expected"
diff -u "$out/expected" "$out/seen"
test "$(wc -l < "$out/seen")" = 11
awk '{buf=buf " " $0; if (buf ~ /]$/ || buf ~ /any axioms$/){gsub(/  +/," ",buf);print buf;buf=""}}END{if(buf!="")exit 1}' "$out/axioms.log" > "$out/flat"
if grep -Ev '(depends on axioms: \[(propext|Classical.choice|Quot.sound)(, (propext|Classical.choice|Quot.sound))*\]|does not depend on any axioms)$' "$out/flat"; then exit 1; fi
echo 'PASS 11 additional results'
