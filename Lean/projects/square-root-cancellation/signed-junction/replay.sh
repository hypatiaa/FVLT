#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
w=$(mktemp -d)
cp "$src"/*.lean "$w/"
lake env bash -eu -c '
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean --version
for f in Node Reserve Cuts Junction Knot Crystal Shift
do
  lean -t 0 -DwarningAsError=true -o "$f.olean" "$f.lean"
  leanchecker "$f"
  echo "PASS $f"
done
' -- "$w"
