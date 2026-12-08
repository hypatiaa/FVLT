#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

reference=${REFERENCE_TREE:-"$HOME/skel_allchi_compose_20261127"}
mathlib=${MATHLIB_TREE:-"$HOME/alpoge_rh_audit_20261120/x/lean/.lake/packages/mathlib"}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$PWD:$(tr -d '\n\r' < "$reference/leanpath.txt")"

hostname
lean --version
printf 'Mathlib '
git -C "$mathlib" rev-parse HEAD
sha256sum SignedProductQuotients.lean
nice -n 10 lean -j1 --trust=0 -DwarningAsError=true -o SignedProductQuotients.olean SignedProductQuotients.lean
printf 'Kernel compile PASS SignedProductQuotients\n'
nice -n 10 leanchecker SignedProductQuotients
printf 'leanchecker PASS SignedProductQuotients\n'
