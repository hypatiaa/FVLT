set -eu
export LEAN_PATH=.:$LEAN_PATH
lean --version
for mod in ClockFourth RosZero RosEta RosIntegral ShuffleRing WheelGap RingWave RingBound HalfRing RingTotals RosAudit RingGrowth; do
  sha256sum "$mod.lean"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  leanchecker "$mod"
  echo "$mod PASS"
done
