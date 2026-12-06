#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
lean_bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
library="$HOME/rule30_theorem_library/v36"
first_panel="$HOME/first_panel_shared_replay_20261205.eSZI5IkN.compact"
first_wider="$HOME/first_panel_left_20261205.3NvAux"
first_moments="$HOME/first_panel_moments_20261205.MGZDlM0p"
first_grid="$HOME/first_panel_shared_grids_20261205.fM4xFYsy.compact"
first_contour="$HOME/first_sample_compact_bridge_20261205.ywENSUuV"
legacy="$HOME/first_sample_contour_20261205.6XEjl6VR/olean"
next_grid="$HOME/next_panel_shared_grids_20261205.dJGKQJzN"
compact="$source_dir.compact"

extra=()
if [[ -n ${NEXT_SHORT_STAGE:-} ]]; then
  extra=(--imports "$NEXT_SHORT_STAGE")
fi
python3 "$source_dir/build-first-sample-compact-bridge.py" \
  --lean "$lean_bin/lean" --mathlib-root "$library" --sources "$source_dir" \
  --imports "$first_panel" --imports "$first_wider" --imports "$first_moments" \
  --imports "$first_grid" --imports "$first_contour" --imports "$legacy" \
  --imports "$next_grid" "${extra[@]}" --out "$compact" "$@"
