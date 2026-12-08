#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

reference=${REFERENCE_TREE:-"$HOME/skel_allchi_compose_20261127"}
garcia=${GARCIA_OBJECTS:-"$HOME/garcia_principal_join_20261208.IFohUp/obj"}
mathlib=${MATHLIB_TREE:-"$HOME/alpoge_rh_audit_20261120/x/lean/.lake/packages/mathlib"}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$PWD:$garcia:$(tr -d '\n\r' < "$reference/leanpath.txt")"

hostname
lean --version
printf 'Mathlib '
git -C "$mathlib" rev-parse HEAD
sha256sum GarciaSupercharUnconditional.lean
nice -n 10 lean -j1 --trust=0 -DwarningAsError=true -o GarciaSupercharUnconditional.olean GarciaSupercharUnconditional.lean
printf 'Kernel compile PASS GarciaSupercharUnconditional\n'
nice -n 10 leanchecker GarciaSupercharUnconditional
printf 'leanchecker PASS GarciaSupercharUnconditional\n'
