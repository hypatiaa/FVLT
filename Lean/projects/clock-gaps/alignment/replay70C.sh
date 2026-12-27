#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Excess49 Block49 Second49 Refs70C; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "${m//\//.}" && echo "PASS $m") 2>&1 | tee "$m.log"
done
