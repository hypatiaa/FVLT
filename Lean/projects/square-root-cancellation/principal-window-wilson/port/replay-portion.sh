#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
upstream="${1:-$HOME/alpoge_rh_audit_20261120/x/lean}"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
dependencies=$(find "$upstream/.lake/packages" -type d -path '*/.lake/build/lib/lean' -printf '%p:')
export LEAN_PATH=".:${dependencies%:}"

lean --version
printf 'Mathlib '
git -C "$upstream/.lake/packages/mathlib" rev-parse HEAD
sha256sum WilsonMechanism.lean Audit.lean
lean -j1 --trust=0 -DwarningAsError=true -o WilsonMechanism.olean WilsonMechanism.lean
printf 'Strict WilsonMechanism compile PASS\n'
lean -j1 --trust=0 -DwarningAsError=true --run Audit.lean
printf 'Recursive polygon dependency audit PASS\n'
leanchecker WilsonMechanism
printf 'leanchecker PASS WilsonMechanism\n'
