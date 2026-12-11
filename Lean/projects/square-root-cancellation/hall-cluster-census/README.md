# Policy-3 Hall clusters and finite radius census

This package records the general Lean reductions and arithmetic checks on
finite native matching-and-cover receipts. The independent uniform Hall
estimate remains open.

- **ClusterCollar.lean** proves the maximum of the reserved collar charge,
  the exclusive-supply bound and its slack, and the combined cut bound for
  separated clusters, collars, and deep demand.
- **DualHallCut.lean** proves the exact reverse cut and its population
  correction. The common cap can be checked on positive cuts after adding
  the positive part of the negative-minus-positive population difference.
- **RadiusCensus.lean** checks arithmetic for 40 native point records,
  the radius control at 50 million, and coverage of the four certified
  windows. The native solver and its vertex-cover check establish the
  point counts. The kernel check verifies their supplied values and the
  window block accounting.

## Two finite budgets

At radius 1.151√X, the absolute unmatched Möbius weight exceeds the unit
square-root budget at three of the 40 checkpoints. The narrow-radius
windows record another view of the same obstruction, with 1,283 certified
failures and no undecided cutoffs in the tested windows. These tests use
twice the sum of the two class deficits plus the absolute boundary.

A per-side Hall assignment uses the **maximum** of the two class deficits
as its common number of spare slots. All 40 point records satisfy the
unit square-root cap for that maximum. At 50 million the two deficits are
1,817 and 2,122, so 2,122 slots per side suffice at the original radius,
below the square-root floor of 7,071. The absolute unmatched weight is
7,879 at the same cutoff.

At radius 1.25√X the 1,025-cutoff window around 50 million passes the
absolute-weight budget. The exact point weight at 50 million becomes
6,975, leaving **96 units of Möbius weight**, which is a margin of 24
matches. The widened optimum gains 226 matches over the narrow optimum.
Neither finite test supplies an all-cutoff bound.

## Where the observed charge comes from

At 50 million the low-rank interior contributes −321 and the higher
ranks contribute +2,088. The same-cut interior excess is 1,767,
152 above the positive Hall allowance of 1,615 for the **absolute-weight**
test. The cluster collars raise the charge to 1,817. Thus this observed
failure already starts inside the cores.

Widening that **frozen** cut, with its original collars, gives its interior
341 new neighbors across ranks 2, 4, 6, and 8, in counts 35, 143, 95, and
68. The 68 rank-8 targets are all supplied by positive rank-8 shells.
The interior excess drops to 1,426. The full frozen cut gains 361 and
drops to 1,456. The wider graph's optimum cuts have positive deficiency
1,591, so the frozen cut understates the worst residual at the wider
radius. The certified unit-weight threshold multiplier lies in
((1.236,1.237]). The endpoint weights are 7,075 and 7,071.

The replays at 50,000 also record a genuine overlap with 13 repeated
neighbors and four repeated demands. Its union has 10 demands and
14 neighbors. The released FVLT Fourier 0.22.1 checkout handles this
overlap. Sorting source streams to repair a separate fresh neighbor
checker was tested in an isolated replay, outside that release.

## Reproduction

- [Finite census](CENSUS.json) · [Failure windows](FAILURE-WINDOWS.tsv)
- [Radius controls](RADIUS-CONTROLS.tsv) · [Overlap records](FRESH_LONG_CORES.json)
- [Frozen-cut transition](TRANSITION.json) · [Native transition receipt](NUCLEUS_TRANSITION.tsv)
- [Kernel replay](NUCLEUS_REPLAY.txt) · [Literal Lean data generator](generate_radius_data.py)
- [Native census write-up](NATIVE_CENSUS.md) · [Native census source](census.cpp)

Run `python generate_radius_data.py CENSUS.json TRANSITION.json RadiusCensusData.lean`
to regenerate the Lean literals. The upstream proof sources in the kernel
receipt are CrystalBridge from farey-character-bridge, LargePairBoundary
and EndpointSurplusBound from prime-switch, OverlappingHallCuts and
HallOverlapExample from hall-overlap, Policy3BandHall from hall-aggregate,
and ExclusiveSupply and CollarPrefix from hall-collars. Compile those
first in the order recorded by the receipt. Compile ClusterCollar,
DualHallCut, RadiusCensusData and RadiusCensus in that order using
Lean 4.35.0 and the Mathlib commit printed in the receipt. The replay
compiled all modules with warnings as errors and ran leanchecker.
