#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$HOME/rule30_theorem_library/v36"
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
first_grid="$HOME/first_panel_shared_grids_20261205.fM4xFYsy.compact"
first_panel="$HOME/first_panel_shared_replay_20261205.eSZI5IkN.compact"
base="$HOME/first_sample_compact_bridge_20261205.ywENSUuV"
legacy="$HOME/first_sample_contour_20261205.6XEjl6VR/olean"
if [[ -v FIRST_GRID_PROOF_DIR ]]; then first_grid="$FIRST_GRID_PROOF_DIR"; fi
if [[ -v FIRST_PANEL_PROOF_DIR ]]; then first_panel="$FIRST_PANEL_PROOF_DIR"; fi
export LEAN_PATH="$PWD:$first_grid:$first_panel:$base:$legacy"
if [[ -v NEXT_PANEL_PROOF_DIR ]]; then
  export LEAN_PATH="$PWD:$NEXT_PANEL_PROOF_DIR:$first_grid:$first_panel:$base:$legacy"
fi
export PATH="$tc:$PATH"
for package in "$root"/.lake/packages/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
build() {
  printf 'Compiling %s\n' "$1"
  lean -j1 -DwarningAsError=true -o "$1.olean" "$1.lean"
}
if [[ "$#" -gt 0 ]]; then
  for name in "$@"; do build "$name"; done
  exit
fi
test -v NEXT_PANEL_PROOF_DIR
lean --version
git -C "$root/.lake/packages/mathlib" rev-parse HEAD
build NextPanelGridMoments
build NextPanelGridModel
build NextPanelGridGeometry
export -f build
printf 'NextPanelGridPoints%02d\n' $(seq 0 5) | xargs -r -P4 -n1 bash -c 'build "$1"' _
build NextPanelGridFinal
replayer="$base/ReplayCompactTarget.lean"
for name in NextPanelGridMoments NextPanelGridModel NextPanelGridGeometry \
    $(printf 'NextPanelGridPoints%02d ' $(seq 0 5)) NextPanelGridFinal; do
  lean -j1 --run "$replayer" "$name"
done
sha256sum NextPanelGridFinal.lean NextPanelGridFinal.olean NextPanelGridFinal.olean.private
echo "PASS next-height 36 direct and 36 reflected grid disks and contour residuals"
