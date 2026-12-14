#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
log=$(mktemp)
bash "$here/../SCOUT_CODED_TRUTH_20261213/replay.sh" | tee "$log"
build=$(sed -n 's/^Build directory //p' "$log")
test -f "$build/FVLT/StageComparison.olean"
bash "$here/verify.sh" "$build"
