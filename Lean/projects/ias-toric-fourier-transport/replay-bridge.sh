#!/usr/bin/env bash
set -euo pipefail

bridge=$(cd -- "$(dirname -- "$0")" && pwd)
export LEAN_PATH="$bridge:${LEAN_PATH:-}"

cd "$bridge"
case "${1:-all}" in
  fvlt|all)
    core="$bridge/ChartTransport.lean"
    if [ ! -f "$core" ]; then core="$(dirname -- "$bridge")/ChartTransport.lean"; fi
    faces="$bridge/SquarefreeFaces.lean"
    if [ ! -f "$faces" ]; then faces="$(dirname -- "$bridge")/SquarefreeFaces.lean"; fi
    lean --trust=0 --root="$(dirname -- "$core")" -o ChartTransport.olean "$core"
    lean --trust=0 -o FVLTDivisorAtlasV1.olean FVLTDivisorAtlasV1.lean
    lean --trust=0 --root="$(dirname -- "$faces")" -o SquarefreeFaces.olean "$faces"
    lean --trust=0 -o FVLTSquarefreeFaces.olean FVLTSquarefreeFaces.lean
    lean --trust=0 -o JointCompat.olean JointCompat.lean
    lean --trust=0 -o FourierHelix.olean FourierHelix.lean
    lean --trust=0 -o FVLTCoordinateTransport.olean FVLTCoordinateTransport.lean
    ;;
  ias) ;;
  *) exit 2 ;;
esac

if [ "${1:-all}" != fvlt ]; then
  lean --trust=0 -o IASToricChartTransport.olean IASToricChartTransport.lean
fi
