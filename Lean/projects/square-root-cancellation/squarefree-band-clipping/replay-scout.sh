#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
cache="${1:-$HOME/rule30_theorem_library/v36}"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
dependencies=$(find "$cache/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:')
export LEAN_PATH=".:${dependencies%:}"

lean --version
printf 'Mathlib '
git -C "$cache/.lake/packages/mathlib" rev-parse HEAD
sha256sum SquarefreeBandClip.lean
lean -j1 -DwarningAsError=true -o SquarefreeBandClip.olean SquarefreeBandClip.lean
leanchecker SquarefreeBandClip
printf 'leanchecker PASS SquarefreeBandClip\n'
