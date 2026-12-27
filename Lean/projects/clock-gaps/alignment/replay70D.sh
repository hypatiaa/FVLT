#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Cascade49 Net49 Refs70D; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "${m//\//.}" && echo "PASS $m") 2>&1 | tee "$m.log"
done
