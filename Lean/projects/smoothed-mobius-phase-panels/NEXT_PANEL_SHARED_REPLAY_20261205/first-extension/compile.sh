#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
library="$HOME/rule30_theorem_library/v36"
bin="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
panel="$HOME/first_panel_shared_replay_20261205.eSZI5IkN.compact"
grid="$HOME/first_panel_shared_grids_20261205.fM4xFYsy.compact"
moments="$HOME/first_panel_moments_20261205.MGZDlM0p"
first="$HOME/first_sample_compact_bridge_20261205.ywENSUuV"
legacy="$HOME/first_sample_contour_20261205.6XEjl6VR/olean"
libraries=$(find "$library/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:' | sed 's/:$//')
export PATH="$bin:$PATH"
export LEAN_PATH="$PWD:$panel:$grid:$moments:$first:$legacy:$library/.lake/build/lib/lean:$libraries"
for target in "$@"; do
  "$bin/lean" -j1 -o "$target.olean" "$target.lean"
done
