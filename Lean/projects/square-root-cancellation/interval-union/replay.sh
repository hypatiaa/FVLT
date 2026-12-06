#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
library="${1:-$HOME/rule30_theorem_library/v36}"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin:$PATH"
dependencies=$(find "$library/.lake/packages" -type d -path "*/.lake/build/lib/lean" -printf '%p:')
export LEAN_PATH=".:${dependencies%:}"

hostname
lean --version
printf 'Mathlib '
git -C "$library/.lake/packages/mathlib" rev-parse HEAD
modules=(IntervalUnionRecurrence IntervalUnionRunning IntervalUnionScan IntervalUnionAudit)
for module in "${modules[@]}"; do
  sha256sum "$module.lean"
  lean -j1 -DwarningAsError=true -t0 -o "$module.olean" "$module.lean"
  leanchecker "$module"
  printf 'leanchecker PASS %s\n' "$module"
done
printf 'Joined replay PASS\n'
