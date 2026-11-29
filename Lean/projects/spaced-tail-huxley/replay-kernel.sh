#!/usr/bin/env bash
set -euo pipefail

packet=$(cd -- "$(dirname -- "$0")" && pwd)
project=${1:-"$HOME/rule30_prize_research_2026_10_26/Rule30PrizeKit"}
packages=$(cd -- "$project/.lake/packages" && pwd)
lean_bin=${LEAN_BIN:-"$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"}
mathlib_commit=56a005855ea17e0b0958f73ec801ae140b0a1679
version=$("$lean_bin" --version)
[[ "$version" == *"version 4.35.0,"* ]] || { echo "Unexpected Lean version: $version" >&2; exit 1; }
[[ "$(git -C "$packages/mathlib" rev-parse HEAD)" == "$mathlib_commit" ]] ||
  { echo "Expected mathlib $mathlib_commit in $packages/mathlib" >&2; exit 1; }
(
  cd "$packet/vendor/salt"
  sha256sum -c SHA256SUMS
)
build=$(mktemp -d)
cp -R "$packet/vendor/salt/Salt" "$build/Salt"
cp "$packet/LogKernel.lean" "$packet/KernelAudit.lean" "$build/"
cd "$build"
export LEAN_PATH="$build"
for lib in "$packages"/*/.lake/build/lib/lean; do
  [[ -d "$lib" ]] && LEAN_PATH+=":$lib"
done
printf 'Building the kernel in %s with %s\n' "$build" "$version"
for mod in Kusmin VdCorput2 Basic DerivTest DerivTestK ZetaBlock ZetaGrowth; do
  "$lean_bin" -j2 -o "Salt/ExpSum/$mod.olean" "Salt/ExpSum/$mod.lean"
done
"$lean_bin" -j2 -o LogKernel.olean LogKernel.lean
"$lean_bin" -j2 KernelAudit.lean
