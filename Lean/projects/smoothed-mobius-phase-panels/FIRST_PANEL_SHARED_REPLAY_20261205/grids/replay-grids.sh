#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$HOME/rule30_theorem_library/v36"
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
base="$HOME/first_sample_compact_bridge_20261205.ywENSUuV"
legacy="$HOME/first_sample_contour_20261205.6XEjl6VR/olean"
export PATH="$tc:$PATH"
panel="${PANEL_PROOF_DIR:-$HOME/first_panel_shared_replay_20261205.eSZI5IkN}"
export LEAN_PATH="$PWD:$panel:$panel.compact:$base:$legacy"
for package in "$root"/.lake/packages/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
if [[ "$#" -eq 0 ]]; then
  set -- PanelContour PanelDisk PanelDerivative PanelEndpoint PanelGridFormula PanelGridBlocks PanelGridAssembly PanelGridOuter
fi
for module in "$@"; do
  printf 'Compiling %s\n' "$module"
  "$tc/lean" -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
