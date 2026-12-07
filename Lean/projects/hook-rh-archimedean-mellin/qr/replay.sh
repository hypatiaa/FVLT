#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  printf 'Usage: bash %s /path/to/lake/project\n' "$0" >&2
  exit 2
fi

qr_dir=$(cd "$(dirname "$0")" && pwd)
mellin_dir=$(dirname "$qr_dir")
lake_dir=$(cd "$1" && pwd)
mathlib_rev=56a005855ea17e0b0958f73ec801ae140b0a1679
if [[ $(git -C "$lake_dir/.lake/packages/mathlib" rev-parse HEAD) != "$mathlib_rev" ]]; then
  printf 'Expected Mathlib commit %s\n' "$mathlib_rev" >&2
  exit 2
fi

lean_bin=$(cd "$lake_dir" && lake env which lean)
base_lean_path=$(cd "$lake_dir" && lake env printenv LEAN_PATH)
version=$("$lean_bin" --version)
printf '%s\n' "$version"
if [[ $version != *"version 4.35.0,"* ]]; then
  printf 'Expected Lean 4.35.0\n' >&2
  exit 2
fi

build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$base_lean_path"
checker="$(dirname "$lean_bin")/leanchecker"
printf 'Replay artifacts: %s\n' "$build_dir"

build_modules() {
  local source_dir=$1
  shift
  local module
  (
    cd "$source_dir"
    for module in "$@"; do
      printf 'Compile with warnings as errors: %s\n' "$module"
      "$lean_bin" -DwarningAsError=true -o "$build_dir/$module.olean" "$module.lean"
    done
  )
  (
    cd "$build_dir"
    "$checker" -v "$@"
  )
}

build_modules "$mellin_dir" RelativeFock RelativeFockBridge ArchimedeanGammaMoments ScalarGaussianQR \
  QRLeadingMinor BartlettMellinBridge StaircaseQRMellin
build_modules "$qr_dir/rank-two" GaussianRadius GammaTwo GaussianRotation QR2Geometry \
  QR2DiagonalLaw HaarTensorization UnitaryTwoCompact QR2JointLaw AxiomAudit
build_modules "$qr_dir/rank-three" GammaThree ResidualGaussianThree QR3Frame QR3Block \
  GaussianPiRotation PositiveQR UnitaryThreeCompact QR3JointLaw AxiomAuditQR3
build_modules "$qr_dir/all-rank" QRAllFrame GaussianPiRadius AllRankQRBlock AllRankUnitaryCompact \
  RecursiveResidual RecursivePivots RecursiveFactors AllRankJointLaw AxiomAuditQRAll
build_modules "$mellin_dir/staircase" LeadingGaussian AmbientMellin StaircaseQRTransport \
  StaircaseAngular ConcreteStaircaseMellin StaircaseEvaluation PinnedHighestPolyPort \
  PinnedStaircaseArithmetic HighestPolyStaircaseMellin AxiomAuditStaircase
build_modules "$mellin_dir/marked-period" GaussianMonomials GaussianFischer MarkedGaussian \
  DeterminantMixing AxiomAuditMarked
