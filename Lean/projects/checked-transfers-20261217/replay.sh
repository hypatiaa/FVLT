#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python3 verify.py
case "$1" in
 math)
  deps="SquarefreeBandClip TwistedCount CompositeTransform CompositeSectors CompositeEnergy CompositeTwists FareyBlock ConductorSupport SectorInterference"
  targets="WalshFaceTransfer Potential SmallQuotient HardPrime LogGaussianMellin DyadicLift DyadicForms DyadicUnitFibre LiuPartIIEquations26to29 LiuPartIVCores LiuProp36PeriodExchange LiuProp39AndSec41Injectivity" ;;
 phase) deps=VernierPhoton; targets="Momentum Phase" ;;
 budget) deps=""; targets=Budget ;;
 *) exit 2 ;;
esac
if [ -n "$deps" ]; then python3 verify.py fetch; fi
lean --version
mkdir -p "build/$1"
export LEAN_PATH="$PWD/build/$1:${LEAN_PATH:-}"
for m in $deps; do
  lean -R deps -o "build/$1/$m.olean" "deps/$m.lean"
done
for m in $targets; do
  lean -o "build/$1/$m.olean" "$m.lean"
  if [ "$1" != budget ]; then leanchecker "$m"; fi
done
