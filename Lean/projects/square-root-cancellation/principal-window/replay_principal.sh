#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
reference="${1:-$HOME/skel_allchi_compose_20261127}"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH=.:$(tr -d '\n\r' < "$reference/leanpath.txt")
lean --version
sha256sum FixedCharacterBand.lean PrincipalHost.lean PrincipalBand.lean
for module in FixedCharacterBand PrincipalHost PrincipalBand; do
    lean -j1 --tstack=400000 -DwarningAsError=true -t0 -o "$module.olean" "$module.lean"
done
printf 'Joined Lean compile PASS\n'
