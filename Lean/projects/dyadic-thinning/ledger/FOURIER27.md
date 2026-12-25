# Small divisors and the Fourier cross term

Continue from [primitive inversion](INVERSION.md). Write c(n) for Möbius restricted to integers coprime to six in (X/2, X], extended by zero. For a positive shift r and 1 ≤ d ≤ D, the bin is zero unless d divides r. Otherwise it is μ(d) times the sum of c(n)c(n+r) over multiples n of d. The diagonal includes the factor μ(d)², so nonsquarefree divisors do not contribute. The off-diagonal sums products of distinct bins at the same shift. The statements below use direct finite sums.

## Finite check

[Computed values](results27.csv) use H = floor √X, K the largest divisor count among even shifts H ≤ r < 2H and D = ceil √(KH). The comparison over all positive shifts keeps this D. At X = 187, H = 13, K = 8 and D = 11. The block has diagonal 16 and cross term +2. All positive shifts give diagonal 274 and cross term −74. Across X = 36 through 2048 inclusive, 826 blocks had positive cross term. None of the all-shift totals did. Both cross terms were negative at the twelve larger preselected cutoffs in the last twelve rows. These computations are separate from the Lean proofs.

The columns diag and cross refer to the block. The all prefix widens the shift range. The pair15 column counts both orders of the interaction between d = 1 and d = 5. The one column isolates the d = 1 diagonal. The two absOff columns sum absolute products before cancellation. The peakTau column counts the largest number of nonzero bins at a single block shift.

## Lean 4.35.0 and kernel replay

### Small divisors and the Fourier cross term

The sign can change when the range of shifts changes. At X = 187 the computed cross term is +2 in the block and −74 over all positive shifts. These are finite calculations. The uniform diagonal bound remains open.

- [Put every shift on the same divisor list](Diagonal27.lean#L5) · [replay](Diagonal27.log) — For a positive shift r, index the small-divisor sum by all integers from 1 through D. Put zero in each bin whose divisor does not divide r.
- [Separate diagonal energy from signed products](Diagonal27.lean#L16) · [replay](Diagonal27.log) — Over any finite set of positive shifts the energy equals the sum of squared Möbius-weighted bins plus their signed products over ordered pairs of distinct bins. Each unordered pair occurs twice.
- [Control the cross term by the diagonal](Diagonal27.lean#L26) · [replay](Diagonal27.log) — If each positive shift has at most K divisors, the signed cross term is at most (K − 1) times the diagonal. This upper bound allows a positive cross term. K can grow with the range.
- [Locate the unavoidable first column](Tail27.lean#L4) · [replay](Tail27.log) — For D ≥ 1 the diagonal includes the sum of squared unrestricted band correlations at d = 1. Any upper bound for this diagonal must already control that first column.
- [Bound the large-divisor diagonal tail](Tail27.lean#L11) · [replay](Tail27.log) — For H > 0 and 1 ≤ T ≤ D the diagonal on even shifts from H inclusive to 2H exclusive grows by at most 2HX²/T² when the cutoff rises from T to D. Taking T = ⌈√H⌉ leaves at most 2X² in the tail. The small columns still need an independent bound.
