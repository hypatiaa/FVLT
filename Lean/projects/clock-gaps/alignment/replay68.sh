#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Rect43 Layer43 Gate43 Parity43 D43 Refs68; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
