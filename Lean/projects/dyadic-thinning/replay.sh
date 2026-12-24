#!/bin/bash
set -eu
ulimit -c 0
lean --version | grep 'version 4.35.0'
replay() {
 m="$1"
 lean --version >"$m.log"
 lean -j2 -o "$m.olean" "$m.lean" >>"$m.log" 2>&1 || { tail -22 "$m.log";exit 1; }
 if grep -E 'sorryAx|declaration uses .sorry' "$m.log"; then exit 1; fi
 echo "Compiler exit 0" >>"$m.log"
 sha256sum "$m.lean" >>"$m.log"
 echo "$m"
}
mp="${LEAN_PATH:-}"
export LEAN_PATH=.
for m in Walker UniformSplit Delayed Compensation GarciaRows CrtRows TwistRows DivRows DirectTail PositiveProjection MeetTransport AtomLift LiftVernier ReflectedBudget HeightAccepted HeightBand HeightTransfer RankPair FourRanks Collision61 MarginAccepted TransportAccepted LiftAccepted ErgoWinding DyadicPair; do replay "$m"; done
export LEAN_PATH=".:$mp"
for m in TripleView WindCap ClockCore SlowOverlap Dyadic Thinning Charge Reuse Spacing Signed Partners Five Cross Band Advance Jumps Bridge Paths Congestion Potential; do replay "$m";done
