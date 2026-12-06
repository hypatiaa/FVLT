#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 7 ]]; then
  printf '%s\n' "usage: $0 SOURCE_DIR MOMENTS_DIR GRID_COMPACT LEGACY_ADAPTERS FIRST_COMPACT FIRST_LEGACY LEAN_V36" >&2
  exit 2
fi

src=$(realpath "$1")
moments=$(realpath "$2")
grid=$(realpath -m "$3")
adapters=$(realpath "$4")
first_compact=$(realpath "$5")
first_legacy=$(realpath "$6")
library=$(realpath "$7")
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
compact="$src.compact"
export PATH="$bin:$PATH"

build() {
  python3 "$src/build-first-sample-compact-bridge.py" \
    --lean "$bin/lean" --mathlib-root "$library" \
    --sources "$src" --sources "$adapters" \
    --imports "$moments" --imports "$grid" \
    --imports "$first_compact" --imports "$first_legacy" \
    --out "$compact" "$@"
}

build PanelBatchAssembly PanelMomentToSums
until [[ -f "$moments/PanelSharedMomentDisks.olean" && -f "$grid/PanelGridFinal.olean" ]]; do
  if [[ ! -f "$moments/PanelSharedMomentDisks.olean" && -f "$moments/full-run.pid" ]]; then
    pid=$(cat "$moments/full-run.pid")
    state=$(ps -o stat= -p "$pid" || true)
    if [[ -z "$state" || "$state" == *Z* ]]; then
      # The finishing watcher may still be checking the completed root certificate.
      if [[ ! -f "$moments/AuditPanelMoment000001To691009.olean" ]]; then
        tail -25 "$moments/full-run.log" >&2
        exit 1
      fi
    fi
  fi
  sleep 20
done

build PanelIntegratedFinal
libraries=$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
export LEAN_PATH="$compact:$moments:$grid:$first_compact:$first_legacy:$libraries"
cd "$compact"
for target in PanelSampleAnchors PanelComplexFactors PanelBatchAssembly PanelMomentEvaluation \
    PanelMomentToSums PanelGridFinal PanelSharedMomentDisks PanelIntegratedFinal; do
  /usr/bin/time -f 'elapsed_seconds=%e peak_rss_kib=%M' \
    "$bin/lean" -j1 --run "$src/ReplayCompactTarget.lean" "$target"
done
sha256sum PanelIntegratedFinal.lean PanelIntegratedFinal.olean PanelIntegratedFinal.olean.private
