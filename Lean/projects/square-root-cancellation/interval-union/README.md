# Exact interval-union recurrence

The input gives the ordered positive positions, the compatible prefix length
`past(i)` for each start, the first admissible start `first(j)` for each
endpoint, two negative prefix counts, and a strip flag on each position.
The interval excess is `(j − i + 1) − (U_j − L_i)`. It splits into the
left contribution `L_i − i` and the right contribution `j + 1 − U_j`.

Lean proves that the recurrence gives the greatest score over legal unions
and that every finite output is attained. This holds both with the empty
union allowed and with a strip hit required. The strip score is bottom when no
legal union hits the strip. At each endpoint the recurrence compares skipping
that endpoint with appending an interval to its compatible prefix.

The factored recurrence uses two running maxima over all starts and a third
over starts whose interval hits the strip. On a block break the ordinary
maxima reset to the new start. At a marked endpoint the strip-eligible
maximum becomes the unrestricted maximum over starts. An unmarked endpoint
preserves the strip-eligible maximum within a block.

- [Optimality and attainment](IntervalUnionRecurrence.lean)
- [Running maxima update rules](IntervalUnionRunning.lean)
- [Running maxima applied to the prefix recurrence](IntervalUnionScan.lean)
- [Two-block calculation and axiom audit](IntervalUnionAudit.lean)
- [Scout replay log](SCOUT_REPLAY.log)

The Lean input accepts the counts and bounds from the ordered interval
model. The geometric reduction to that model and the arithmetic recount
of the saved Möbius cuts are recorded in the
[Möbius-band replay report](MOBIUS_BAND_REPLAY.md).
The recurrence uses no RH or GRH assumptions. A uniform estimate for its
outputs as the cutoff grows remains open.

On Scout, run `bash replay.sh` from this directory with Lean 4.35.0 and the
installed v36 Mathlib build.
