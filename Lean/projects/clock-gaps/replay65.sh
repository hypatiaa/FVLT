#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Mixed Cap Cap30 PrimeLock LockCount Prime31 Refs65; do
  (lean --version && sha256sum "$m.lean" && lean -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo PASS) 2>&1 | tee "$m.log"
done
