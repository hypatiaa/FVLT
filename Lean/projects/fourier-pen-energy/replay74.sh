#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
run() {
 for m in "$@"; do
  (lean --version && sha256sum "$m.lean" && lean -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker "$m" && echo "PASS $m") 2>&1 | tee "$m.log"
 done
}
run WindCap ClockCore Dyadic Thinning Charge Signed Partners Capacity60 Prime60 Four60 Hit60 Change60 Hit61 Ledger61 Budget61 Moves61 AddressAudit60 & p0=$!
run Wheel57 Order58 Mean58 Band58 Same58 Threshold58 Family58 Wilson59 Completion61 Control61 D60Address D61Combined D61Audit Alias61 Mask61 Range61 Support61 Vote61 & p1=$!
run FourierHelix PanelOrbit SeifertPen Tick Energy LissajousGCD Centers Across IntegerCrossings EnergyDoubling ClockHalf & p2=$!
run ShellSeed Weighted Actual Joint RamanujanShells Family Wheel Blind Magnitude DC & p3=$!
wait "$p0"
wait "$p1"
wait "$p2"
wait "$p3"
run Refs74
