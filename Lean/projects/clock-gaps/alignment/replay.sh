#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Margin PrimeGate Actual Ratio38 A39 Trim Mask Growth D40 Align Fiber Mass D41 Phase42 Cost42 D42 Top42 Energy42 Refs67; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
