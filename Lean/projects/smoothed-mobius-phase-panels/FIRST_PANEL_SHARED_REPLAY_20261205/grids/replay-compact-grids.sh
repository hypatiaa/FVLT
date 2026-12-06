#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="$HOME/rule30_theorem_library/v36"
tc="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin"
panel="$HOME/first_panel_shared_replay_20261205.eSZI5IkN"
if [[ -v PANEL_PROOF_DIR ]]; then panel="$PANEL_PROOF_DIR"; fi
base="$HOME/first_sample_compact_bridge_20261205.ywENSUuV"
legacy="$HOME/first_sample_contour_20261205.6XEjl6VR/olean"
out="$src.compact"
if [[ -v GRID_PROOF_DIR ]]; then out="$GRID_PROOF_DIR"; fi
test -f "$panel.compact/PanelReferenceCenters.olean"
mkdir -p "$out"
sed 's/"FirstSample", "Enclosure"/"FirstSample", "PanelGrid", "Enclosure"/' \
  "$panel/build-first-sample-compact-bridge.py" > "$out/build-panel-grid-compact.py"
"$tc/lean" --version
git -C "$root/.lake/packages/mathlib" rev-parse HEAD
python3 "$out/build-panel-grid-compact.py" --lean "$tc/lean" --mathlib-root "$root" \
  --sources "$src" --imports "$panel.compact" --imports "$base" --imports "$legacy" \
  --out "$out" PanelGridFinal
export PATH="$tc:$PATH"
export LEAN_PATH="$out:$panel.compact:$base:$legacy"
for package in "$root"/.lake/packages/*; do
  if [[ -d "$package/.lake/build/lib/lean" ]]; then
    LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"
  fi
done
replayer="$panel.compact/ReplayCompactTarget.lean"
if [[ ! -f "$replayer" ]]; then
  replayer="$panel/ReplayCompactTarget.lean"
fi
for module in PanelContour PanelDisk PanelDerivative PanelEndpoint PanelGridFormula PanelGridBlocks \
    PanelGridAssembly PanelGridOuter PanelGridMoments PanelGridMomentTactic \
    $(printf 'PanelGridBlock%02d ' $(seq 0 15)) PanelGridMomentBounds PanelGridModel PanelGridPointTactic \
    $(printf 'PanelGridPoints%02d ' $(seq 0 5)) PanelGridFinal; do
  "$tc/lean" -j1 --run "$replayer" "$module"
done
sha256sum "$out/PanelGridFinal.lean" "$out/PanelGridFinal.olean" "$out/PanelGridFinal.olean.private"
echo "PASS 36 direct and 36 reflected grid disks and contour residuals"
