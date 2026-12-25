# Primitive inversion and signed responses

Continue from [layerwise displacement bounds](LAYERS.md). For positive H, the shifts r are even and satisfy H ≤ r < 2H. Use pairs n, n+r with X/2 < n ≤ X−r and the Möbius weight restricted to integers coprime to six. The primitive layer keeps gcd(n,r)=1.

Here D cuts the inversion over divisors of r. These divisors are different from the index g of an exact gcd layer. If D² ≥ KH then the proved bound 2KHX²/D² is at most 2X². A bound on the remaining small-divisor contribution is still needed.


## Lean 4.35.0 and kernel replay

### Möbius inversion inside the primitive moment

Only the large-divisor error is controlled here. Small divisors still need a signed estimate. Independent cancellation remains open.

- [Separate divisors of the shift at D](Inversion26.lean#L11) · [replay](Inversion26.log) — For a positive shift r, sum products whose start is a multiple of d for each divisor d of r. Weight these sums by Möbius values. The parts through D and above D add to the primitive correlation.
- [Count the multiples available to a divisor](Inversion26.lean#L40) · [replay](Inversion26.log) — The absolute sum on starts divisible by d is at most the integer quotient of X by d.
- [Retain the interaction between both parts](Inversion26.lean#L58) · [replay](Inversion26.log) — The primitive energy equals the two sums of squares plus twice the sum of products between the small and large parts at each shift.
- [Price the large divisors at one shift](Incidence26.lean#L6) · [replay](Incidence26.log) — If r has at most K divisors, its squared large-divisor sum costs at most K times the sum of squared contributions above D through 2H.
- [Count shifts divisible by d](Incidence26.lean#L25) · [replay](Incidence26.log) — The sum of squared contributions from one positive divisor d is at most (2H/d)(X/d)².
- [Bound the large-divisor second moment](Incidence26.lean#L52) · [replay](Incidence26.log) — For 1 ≤ D ≤ 2H, with K bounding the divisor counts of all shifts, the large-divisor second moment is at most 2KHX²/D².
- [Compare both energies in either direction](Budget26.lean#L5) · [replay](Budget26.log) — Each energy is bounded by twice the other plus 4KHX²/D², under the same divisor count and cutoff assumptions.
- [When the error fits the quadratic budget](Budget26.lean#L27) · [replay](Budget26.log) — If D² ≥ KH, each energy is bounded by twice the other plus 4X². Thus the two quadratic growth claims are equivalent in this regime. Neither growth claim is proved.

### Which divisibility flips change energy?

These formulas apply to any divisor p greater than one. They give a criterion for change and supply no uniform bound on the signed interaction.

- [Reverse signs at multiples of p](PrimeFlip26.lean#L10) · [replay](PrimeFlip26.log) — A primitive pair cannot have both endpoints divisible by p. Flipping those sites subtracts twice the signed total of affected pairs from the correlation.
- [Shifts divisible by p stay fixed](PrimeFlip26.lean#L26) · [replay](PrimeFlip26.log) — When p divides the shift, divisibility at either endpoint forces divisibility at both. Such pairs contribute nothing to the primitive layer.
- [Measure the energy response](PrimeFlip26.lean#L40) · [replay](PrimeFlip26.log) — At each shift multiply the affected signed sum by the unaffected signed sum. The new energy is the original energy minus four times the total of those products.
- [When does the flip preserve energy?](PrimeFlip26.lean#L48) · [replay](PrimeFlip26.log) — The flip preserves primitive energy exactly when the signed products of the affected and unaffected sums total zero across shifts.
