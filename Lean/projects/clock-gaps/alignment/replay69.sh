#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Third44 Square44 Sparse44 Bulk44 Window44 Merge44 D44 Refs69; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
done
