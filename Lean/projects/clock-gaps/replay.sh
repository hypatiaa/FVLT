#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Locked Growth Exchange Clock3Survivors Isolate Dyadic Dyadic27 SmallGcdObstruction Sparse Gaps Anchor TypeOne Gaps28 Clock2Residual Tail Mixed Refs64; do
  (lean --version && sha256sum "$m.lean" && lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo PASS) 2>&1 | tee "$m.log"
done
