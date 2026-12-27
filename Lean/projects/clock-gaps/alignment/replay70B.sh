#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
for m in Prime46 Tail46 Crowd46 Price46 Cross46 Prefix47 Rough47 Support47 Pair47 Constant47 Coupling47 Cell48 Factor48 Medium48 Split48 Refs70B; do
  (lean --version && sha256sum "$m.lean" && lean -o "$m.olean" "$m.lean" && leanchecker "${m//\//.}" && echo "PASS $m") 2>&1 | tee "$m.log"
done
