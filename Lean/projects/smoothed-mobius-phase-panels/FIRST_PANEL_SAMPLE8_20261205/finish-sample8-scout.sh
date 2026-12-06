#!/usr/bin/env bash
set -euo pipefail

# Run after the paired certificate has finished, or pass --wait to watch that job.
if [ "$#" -ne 5 ] && [ "$#" -ne 6 ]; then
  echo "usage: $0 SOURCE_DIR LEAN_BIN_DIR LIBRARY FIRST_COMPACT FIRST_LEGACY [--wait]" >&2
  exit 2
fi
source_dir=$(realpath "$1")
bin=$(realpath "$2")
library=$(realpath "$3")
first_compact=$(realpath "$4")
first_legacy=$(realpath "$5")
paired="$source_dir/shortsum-full"
compact="$source_dir.compact"
target=AuditShortSum000001To691009

cd "$source_dir"
if [ "${6:-}" = "--wait" ]; then
  while [ ! -r "$paired/$target.olean" ]; do
    pid=$(cat "$paired/full-run.pid")
    state=$(ps -o stat= -p "$pid" || true)
    if [ -z "$state" ] || [[ "$state" == *Z* ]]; then
      if [ -r "$paired/$target.olean" ]; then
        break
      fi
      tail -20 "$paired/full-run.log" >&2
      echo "paired runner exited before writing the full audit module" >&2
      exit 1
    fi
    sleep 30
  done
fi
test -r "$paired/$target.olean"

python3 build-sample8-compact-bridge.py --lean "$bin/lean" --mathlib-root "$library" \
  --sources "$source_dir" --imports "$paired" --imports "$first_compact" --imports "$first_legacy" \
  --out "$compact" --allow Sample8ShortSum --allow "$target" Sample8Final

export PATH="$bin:$PATH"
libraries=$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
export LEAN_PATH="$compact:$paired:$first_compact:$first_legacy:$libraries"
for module in ShortSum000001To691009 "$target" Sample8Final; do
  /usr/bin/time -f 'elapsed_seconds=%e peak_rss_kib=%M' \
    "$bin/lean" -j1 --run ReplayCompactTarget.lean "$module"
done
sha256sum "$compact"/Sample8Final.lean "$compact"/Sample8Final.olean \
  "$compact"/Sample8Final.olean.private "$paired/$target.olean"
