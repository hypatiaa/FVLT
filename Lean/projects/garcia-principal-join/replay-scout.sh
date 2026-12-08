#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

reference=${REFERENCE_TREE:-"$HOME/skel_allchi_compose_20261127"}
energy=${ENERGY_BUILD:-"$HOME/skel_joint_rebuild_20261123/out"}
principal=${PRINCIPAL_BUILD:-"$HOME/fvlt_principal_transfer_20261206.klv7XW"}
mathlib=${MATHLIB_TREE:-"$HOME/alpoge_rh_audit_20261120/x/lean/.lake/packages/mathlib"}
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin:$PATH"
export LEAN_PATH="$PWD/obj:$principal:$energy:$(tr -d '\n\r' < "$reference/leanpath.txt")"

hostname
lean --version
printf 'Mathlib '
git -C "$mathlib" rev-parse HEAD
mkdir -p obj

if (( $# == 0 )); then
    set -- ExtendedRiemannHypothesis StatementPins Slot01_ERH_Atlas_Equiv GarciaPairs \
        SquarefreeBase CoprimeSquarefree PairHeight DenominatorPairs GarciaBalance \
        PrimeConvolutionStage2 GarciaPrimeTorusBridge IntegerReciprocalBand \
        ReciprocalGarciaBand JoinedPrincipalGarcia
fi

for module in "$@"; do
    sha256sum "src/$module.lean"
    nice -n 10 lean -j1 --trust=0 --tstack=400000 --root=src \
        -DwarningAsError=true -t0 -o "obj/$module.olean" "src/$module.lean"
    printf 'Kernel compile PASS %s\n' "$module"
    nice -n 10 leanchecker "$module"
    printf 'leanchecker PASS %s\n' "$module"
done
