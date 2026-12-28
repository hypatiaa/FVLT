#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Wheel57 Rough57 Order58 Mean58 Band58 Same58 Threshold58 Family58 Robin58 D58Residue Audit58 Wilson59 Floor59 D59Energy Audit59 Track59 Paper59 Refs73; do
  (lean --version && sha256sum "$m.lean" && lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
