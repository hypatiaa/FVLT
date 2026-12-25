# Dyadic thinning and the slow clock

## A donor without a single-bill exit

[Lean](BillBarrier.lean) · [Axiom reports and kernel replay for both modules](barrier.log) · [Enumeration](labels.cpp) · [Output](labels.log)

At height 108631 and midpoint 3933600931, lift 0 and residue 1, the computation found that 660 of 664 overloaded donors lack a single-bill exit even before applying protection. Donor 283 has a degree-two alternative. The instance obstructs a universal degree-one strategy. Higher-degree exchanges remain open.

Lean checks that 283 is coprime to the 29 listed bills. With degree one at 283, degree zero at 1 and degree at least three on those bills, the radius-three rule requires a nontrivial gcd. The obstruction assumes coverage of all singleton rows by the list, their degree bounds and eligibility of donor 283's bills. The enumeration and overload counts are external. Reproduce with GNU C++17 using `g++ -std=gnu++17 -O2 labels.cpp -o labels && ./labels`.

After the word-gates replay below, set `export LEAN_PATH="$PWD:../gearbox-gauss/shift-average/word-gates:$LEAN_PATH"` here. Run `lean -o SingleRosette.olean SingleRosette.lean && lean -o BillBarrier.olean BillBarrier.lean && leanchecker SingleRosette && leanchecker BillBarrier`.

## Single-bill exits and rosette rays

[Lean source](SingleRosette.lean) · [Four axiom reports](single.log)

Each row takes one slot from its allowed set. Hall's theorem applied to C copies of each physical slot gives an exact criterion. For every subset of rows, the number of rows must be at most C times the number of distinct slots available to that subset. Thus 551 rows sharing only two possible slots require C ≥ 276. The reported instance at height 97103, lift 0, residue 1, with slots 61771 and 61777 is an external observation. Lean assumes the two counts in this implication. A uniform bound remains open.

For a fixed positive M, the exponent (M−1)j modulo 2M distinguishes digits 0 through M−1. At M = 4 alternating and constant signs have equal digit magnitudes but different zero-frequency outputs. Keeping just the occupied rays and magnitudes loses relative signs. This leaves richer rosette encodings open.

With Lean 4.35.0 and Mathlib on LEAN_PATH, run the [word-gates replay](../gearbox-gauss/shift-average/word-gates/replay.sh) in its directory. Then from this directory run `LEAN_PATH="../gearbox-gauss/shift-average/word-gates:$LEAN_PATH" lean SingleRosette.lean`.

## Ticket congestion

[Read the steps in English](TRANSPORT.md) | [Jump certificates](Jumps.lean) | [Half-turn obstruction](Bridge.lean) | [Labelled routes](Paths.lean) | [Weighted transport](Congestion.lean) | [Overload potential](Potential.lean) | [Gram matrices](../route-clock/gram/README.md)

The layer 5 transfer uses actual squared counts. The existence of suitable weights uniformly over cutoffs remains open. The geometric distance here counts prime edits on squarefree rows. No continuous curvature theorem is assumed. See the compiler logs beside the sources.

[Advance capacity and the two-thirds test](ADVANCE.md) · [Five](Five.lean) · [Cross](Cross.lean) · [Band](Band.lean) · [Advance](Advance.lean)

[Signed clock sums](Signed.lean) · [Replay](Signed.log) · [Experiment](experiments/signed/README.md)

[Shared divisors and coprime partners](Partners.lean) · [Replay](Partners.log) · [Scope and measurements](PARTNERS.md)

The fixed reduced-gap estimate controls one part of the pair sum. A uniform bound on the remaining positive excess is still open.

**Update, 23 December 2026.** The adjacent inequality fails numerically at height 300293. Direct charging to layer 4 remains open. Neither independent cancellation nor the principal window is used as a premise in the capacity estimates here.

## Unconditional decay from clock spacing

[Spacing.lean](Spacing.lean) and its [compiler receipt](Spacing.log) establish, simultaneously for every layer j and cutoff x,

    2^j Qj ≤ 6x (1 + log h),    h = floor(sqrt(3x)).

Within one full clock n, the smallest and largest positions a and b obey n(b−a) < a. A packet with norm above 2^j contains at least 2^j+1 distinct positions. Hence n·2^j ≤ b. Since ndb ≤ 6x, we obtain 2^j d n² ≤ 6x. The occupied clock count is bounded by the largest positive clock. Squaring and summing over rows gives the displayed bound. This uses no principal window. It pays one factor of 2^j. Direct capacity requires two such factors and comparison with the actual base.

## Further finite checks

An FVLT JEPA calibration used the already published height 300293. Its score is not blind evidence. The comparator accepted the transportCost scalar identity only. The attempted directCharge target was unavailable. The separate [fresh scan](experiments/residue/ergo.cpp) prints layers 4 through 11 with nonzero counts and always prints the base. Reproduce with g++ -O3 ergo.cpp -o check and pass heights as arguments. The initial 115-second attempt at 100000007 timed out. A [separate rerun](experiments/residue/checked.csv) on Nucleus finished with positive margins for all reported heavier layers. Layer 5 needed 5520835974388 of 6222487665851 base slots.

A separate [JEPA residue experiment](experiments/residue/trial.json) used 19 active transitions at five fresh heights. Given Q₄ on both row classes, copying the fraction used in rows 1 modulo 6 to rows 5 modulo 6 gave total absolute margin error 19045736. Copying raw demand did better at 10775124. All observed margins for rows 5 modulo 6 were positive. The script computes targets before masking and follows a fixed prediction rule. This is procedural separation, not an independent blind test. Build part.cpp as part and run protocol.py with the FVLT JEPA module on PYTHONPATH.

## Direct transport and reuse

[Charge.lean](Charge.lean) proves a clock interval spans less than d/2, which restricts where large packets can appear. It also proves the ordered-pair injection under a prefix inequality. At x = 30058628617 the counts Q₆ = 249423 and Q₇ = 62672 leave a shortfall of 1265. The counts were obtained by two programs. Lean checks the obstruction given those counts. See [methods](experiments/README.md) and [second calculation](experiments/witness.log).

A weaker sufficient condition lets each layer j ≥ 4 charge 4^(j−4) slots per pair to layer 4. Lean proves that enough slots in each separate layer implies U(A), allowing at most one use per layer per base pair. The sorted assignment itself just restates the capacity requirement. A proof that the arithmetic supplies it is missing.

[Reuse.lean](Reuse.lean) instead pools all layers j > 4. The exact demand is the sum of 4^(j−4) Qj over them. The minimum reuse for unrestricted matching is the ceiling of demand divided by Q₄ when Q₄ is positive. The embedding criterion also works for an empty base. Any fixed uniform reuse cap suffices for U(A). This separate condition can allow a single layer to exceed Q₄. A uniform cap is open.

| Height | Largest individual load / Q₄ | Pooled load / Q₄ | Uses needed |
|---:|---:|---:|---:|
| 32000000 | 0.8660 | 2.4798 | 3 |
| 64000000 | 0.8874 | 2.9114 | 3 |
| 128000000 | 0.8895 | 3.2655 | 4 |

These are finite stress tests. The theorem fourUses checks the final integer comparison assuming the measured counts. It does not compute them. From experiments/capacity run g++ -O3 large.cpp -o large then ./large > large.csv and python3 load.py. See [load table](experiments/capacity/load.log) and [inputs](experiments/capacity/large.csv). The plan in that directory is a separate manual forecast. The earlier study observed 536 distinct heights with active transitions, including exploratory searches. No inference of statistical independence is intended.

## Start with a row

For an integer cutoff x > 0 put h = floor(sqrt(3x)). Use squarefree d < e ≤ h individually coprime to 6 with de > h. Write n = floor(6x/(de)) = 72k + q. Reflect q into i = min(q,71−q). Each entry contributes μ(d)μ(e) to coordinate i when q < 36 and the opposite sign otherwise. A is the sum of squared Euclidean row norms.

[WindCap](WindCap.lean) bounds the fast region n ≥ e by 6x(1+log h), even with arbitrary unit vectors. [ClockCore](ClockCore.lean) groups the remaining entries by **row and full clock n** before projection. Every occupied slow clock satisfies dn² ≤ 6x. Packets of magnitude at most B together cost at most 6B²x(1+log h). For each fixed positive integer B the desired growth for A is equivalent to that of the projected energy of packets larger than B. [SlowOverlap](SlowOverlap.lean) gives a necessary restricted Möbius increment estimate on common upper rows.

## What the new proofs say

Let N(d,j) count slow packets with magnitude in (2^j,2^(j+1)] above 16. Let Qj = ∑d N(d,j)². Squaring the row count before summation charges concentration. Write J = 1 + floor(log₂(3x)) and P = ∑_{0≤j<J} 4^j Qj.

* [Dyadic.lean](Dyadic.lean) proves the endpoints, the estimate H₁₆ ≤ 4 J P, and the transfer U(P) → U(A). Here U(f) means for every positive integer k there is a nonnegative constant C with f(x)^k ≤ C x^(k+1) for every positive integer x. The proof uses the 2k estimate to absorb the logarithmic loss.
* [Thinning.lean](Thinning.lean) proves U(Qj) for every fixed layer by counting its unwrapped clocks. If 4 Q(j+1) ≤ Qj for every j ≥ 4 with j+1 < J, then P ≤ 256 J Q4. If this holds at every cutoff then U(A) follows. This is a sufficient condition. Failure at one step would not disprove U(A).
* These Mathlib results do not invoke the principal window. [ReflectedBudget](ReflectedBudget.lean) independently proves the integer transfer from reflected energy to the positive part of B₀. The Mathlib and Init definitions are separate. No Lean identification between them or proof of RH is claimed.

## Sealed measurements

[24 verified rows](experiments/verified.csv) · [Additional exploratory cutoffs](experiments/dyad.csv) · [First receipt](experiments/dyad_audit.json) · [Second receipt](experiments/pop_audit.json) · [Comparator records](experiments/comparator.json)

At x = ceil(h²/3) the first trial used four successive heights starting at 4131, 5255 and 6010. The target was 4Q5−Q4. All 12 Q5 values were zero. The prediction −N4 tied the baseline with total absolute error 222. After inspecting separate exploratory heights we chose another three groups of four, starting at 16389, 32773 and 65541. This time Q4 was visible. Both layers were occupied and 4Q5 < Q4 in all 12 cases. The zero forecast had absolute error 1,899,039 versus 1,324,292 for −Q4. These consecutive heights are correlated. The sealed prediction target concerned layers 4 and 5 only. The additional columns and deeper checks are retrospective.

Run python3 check_pop.py from experiments to recompute the table by prefix differences and compare against both sets of visible inputs and reveals. The original masks used direct enumeration. The projected empirical energy, packet counts, protocol execution and forecast scores are outside the Lean proof. The comparator checked the scalar identity in DyadicPair.lean after a failed submission. The general transfer was checked separately. The JSON files contain scoped receipt fields, not a database export.

## Other included developments

The earlier signed-split dependencies are included for standalone replay. DirectTail, PositiveProjection, MeetTransport and AtomLift describe residuals and route costs. LiftVernier and ReflectedBudget give the reflected transport. HeightBand, HeightTransfer, RankPair, FourRanks and Collision61 cover the upper band, height changes and finite witnesses. TripleView uses a common vector chart and makes no identification with the full Garden walker. The integer comparator files are independent scalar checks.

## Replay

Lean 4.35.0, Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Use an absolute LEAN_PATH from a matching Mathlib project. From that project run lake env bash -c 'cd /absolute/path/to/dyadic-thinning && bash replay.sh'. Verify SHA256SUMS before replay. The first modules use the standalone Init/Std development. Mathlib modules use the restored search path. Logs record compiler results and the axiom reports requested by each source. This is a compiler check, without a separate kernel replay. The repository license applies to project contributions.

[Protected exits and signed residuals](PROTECTED.md)

[Hall capacity and loop transport](LOOP.md)

## Signed cancellation and payment

[Block pairing and the original shortage](ledger/README.md) covers the distinction between signed closure and paying repriced bills. The uniform estimate remains open.
