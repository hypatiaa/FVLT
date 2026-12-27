#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Shift Cut Last Fixed Transfer Mix Bridge Aligned Positive Orbit32 Repay33 Bsd34 Mix35 Pos36 Pooled Pc37 Refs66; do
  (lean --version && sha256sum "$m.lean" && lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
