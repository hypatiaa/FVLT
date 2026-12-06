#!/usr/bin/env bash
set -euo pipefail

source_dir=$(cd -- "$(dirname -- "$0")" && pwd)
short_stage=$(realpath "$1")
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
export PATH="$lean_bin:$PATH"

"$lean_bin/lean" --version
git -C "$library/.lake/packages/mathlib" rev-parse HEAD
NEXT_SHORT_STAGE="$short_stage" bash "$source_dir/scout-build.sh" NextPanelIntegratedFinal
libraries=$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
export LEAN_PATH="$compact:$first_panel:$first_wider:$first_moments:$first_grid:$first_contour:$legacy:$next_grid:$short_stage:$libraries"

cd "$compact"
for target in PanelIntegratedFinal FirstPanelWider NextPanelSampleAnchors NextPanelComplexFactors \
    NextPanelGridFinal NextPanelBatchAssembly NextPanelRecordedBudget NextPanelWide \
    NextPanelJoinedGate NextPanelShortFinal NextPanelIntegratedFinal; do
  /usr/bin/time -f 'elapsed_seconds=%e peak_rss_kib=%M' \
    "$lean_bin/lean" -j1 --run "$source_dir/ReplayCompactTarget.lean" "$target"
done
sha256sum NextPanelIntegratedFinal.lean NextPanelIntegratedFinal.olean NextPanelIntegratedFinal.olean.private
