#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -lt 5 ] || [ "$#" -gt 6 ]; then
  echo "usage: $0 MOMENT_STAGE PANEL_COMPACT FIRST_COMPACT FIRST_LEGACY LEAN_LIBRARY [--wait]" >&2
  exit 2
fi
stage=$(realpath "$1")
panel=$(realpath "$2")
first=$(realpath "$3")
legacy=$(realpath "$4")
library=$(realpath "$5")
root=AuditPanelMoment000001To691009
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"

cd "$stage"
if [ "${6:-}" = "--wait" ]; then
  while [ ! -r "$root.olean" ]; do
    pid=$(cat full-run.pid)
    state=$(ps -o stat= -p "$pid" || true)
    if [ -z "$state" ] || [[ "$state" == *Z* ]]; then
      if [ -r "$root.olean" ]; then
        break
      fi
      tail -20 full-run.log >&2
      echo "paired moment runner exited before writing the root audit module" >&2
      exit 1
    fi
    sleep 30
  done
fi
test -r "$root.olean"

export PATH="$bin:$PATH"
libs=$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
export LEAN_PATH="$stage:$panel:$first:$legacy:$libs"
"$bin/lean" -j1 -o PanelMomentDisks.olean PanelMomentDisks.lean
"$bin/lean" -j1 -o PanelMomentReferences.olean PanelMomentReferences.lean
/usr/bin/time -f 'seconds=%e peak_kib=%M' \
  "$bin/lean" -j1 -o PanelSharedMomentDisks.olean PanelSharedMomentDisks.lean
for target in PanelMoment000001To691009 "$root" PanelSharedMomentDisks; do
  /usr/bin/time -f 'seconds=%e peak_kib=%M' \
    "$bin/lean" -j1 --run ReplayCompactTarget.lean "$target"
done
sha256sum PanelSharedMomentDisks.lean PanelSharedMomentDisks.olean PanelSharedMomentDisks.olean.private "$root.olean"
