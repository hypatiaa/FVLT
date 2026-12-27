#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in D45/Core Gain45 Cube45 Local45 Ten45 Sharp45 Receipts45 FirstDiff46 SecondPass46 Regime47 Occ48 Refs70A; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "${m//\//.}" && echo "PASS $m") 2>&1 | tee "$m.log"
done
