# Early split costs on all subintervals of two finite bands

[Lean](IntervalBudget.lean) · [Kernel replay](IntervalBudget.log) · [Folded](Folded.lean) · [LaneGrid](LaneGrid.md)

**Exact obstruction.** On the integer interval (7680,7687] in lane 1 at frequency zero, only the primes 7681 and 7687 contribute. They have equal Möbius sign. Write D for the diagonal sum of their reciprocal squares. The squared lane exceeds 1.99 D, the residual at modulus 1260 equals D, and every refinement from 6 with factor product 210 costs more than 0.99 D in positive splits. Thus a residual-only benchmark such as 1.56 D cannot serve as a bound for the complete squared lane on all intervals. This example concerns constructive interference. It does not disprove a uniform square-root estimate with a different constant or scale loss.

## Lean scope

- IntervalBudget.pair, pair_residual and forced_cost prove the three claims above.
- accounting decomposes the total bill exactly into the squared lane, the sum of the negative parts of successive energy differences, and the signed excess of the supplied residual caps over the true cell energies. With certified caps both extra terms are nonnegative.
- folded_certificate combines folded occupation upper bounds and conductor 2, 3 and 6 lower bounds with the signed cell budget.
- grid accepts any certified cell caps. If for every admissible interval, both lanes and every integer k from 0 through K there is a refinement whose bill is at most V², it gives the LaneGrid source bound (1 + log(2)/2) V for every real frequency of absolute value at most K. The choice can vary by interval, lane and frequency.

The proof uses Lean 4.35.0. Build Folded and its dependencies first. With their oleans and the working directory on LEAN_PATH, run `lean -o IntervalBudget.olean IntervalBudget.lean` then `leanchecker IntervalBudget`. The printed declarations use only standard axioms.

## Finite search

Test every U ≤ a < b ≤ N with b ≤ 2a, lanes 1 and 5 modulo 6 and integer frequencies 0 through 900. The weight is μ(n) exp(−ik log n)/n within the lane. For each interval D is the sum of 1/n² over its nonzero sites. The residual is the sum of squared signed cell totals modulo 1260. We add the positive part of every successive drop in that energy along the path from modulus 6. Compare fixed order 2,3,5,7 and the minimum of all 24 orders by subset dynamic programming.

| U | N | Endpoint pairs per lane | Max residual cap / D | Max best bill / D | Max actual square / D | Max square root of best bill |
|---:|---:|---:|---:|---:|---:|---:|
|1920|4096|2,352,064|1.167384|9.811489|9.811489|0.01706733|
|7680|16384|37,621,504|1.297415|12.762308|12.737255|0.00972579|

Maxima in different columns may occur on different intervals. Only intervals with D positive enter ratios. In the larger band the normalized bill and actual ratio both peak on (7848,11383], lane 1, k = 885. The absolute bill peaks at (7698,15391], lane 1, k = 882. In the smaller band the corresponding witnesses are (3444,3745], lane 1, k = 0 and (1972,3731], lane 5, k = 324. The worst absolute bills agree for fixed and optimized orders to displayed precision. Neither absolute maximum is a certified V. The large normalized peaks persist in the actual signed sums.

The search compresses endpoints across zero terms. For first and last active sites i,j the shortest representative is (i−1,j]. It is admissible precisely when j ≤ 2(i−1) since the active list is restricted to (U,N]. Every interval with that support has the same energies, costs and cap. Empty support gives zero. This leaves 53,864 and 54,604 slices in the small band, 869,632 and 869,713 in the larger one, or 1,664,879,513 slice-frequency evaluations.

The residual uses padded stride-four sample frequencies −24 through 924, eighth-order interpolation with propagated absolute errors and a common log center log(UN)/2. This differs from earlier per-filter centering so the same site estimates can be reused for all endpoints. Sum the site errors for each slot and contrast, cap slot norms by unsigned mass and take the smaller of the folded and binary bounds. Early costs use direct integer-frequency phase sums. These are full-frequency cost evaluations, not an inference from sparse samples alone. No signed target is needed for the interpolated residual.

[Scan code](interval-budget/run.py) · [Incremental engine](interval-budget/scan.c) · [Independent check](interval-budget/audit.py) · [Extrema](interval-budget/summary.log)

The double-precision sweep checked the residual and total inequalities with tolerance 1e−8 D. A separate calculation used trial division, scalar interpolation, direct residue sums and all 24 permutations on 24 extremum records plus 100 seeded records. The search, numerical maxima and floating-point rounding are outside Lean. The open input remains a uniform estimate as the band and frequency range grow. No RH, GRH or principal window assumption enters the tests.
