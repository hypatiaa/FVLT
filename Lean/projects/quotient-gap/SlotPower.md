# From 7560 slots to the full weighted product integral

[Lean](SlotPower.lean) · [Replay](SlotPower.log) · [Analytic hand argument](SixGridAnalytic.md) · [Signed accounting](SixGrid.md) · [Tail estimate](TailPower.md)

The frequency cutoff of TailPower.product is X R³⁰ / H. For positive R and H ≥ R⁹, if R²¹ ≤ X ≤ Uᵖ then this cutoff is at most X² ≤ U²ᵖ. The exponent p must stay fixed to apply the polynomial-band hand argument uniformly. For example, U ≥ √X allows p = 2. The extra scale restrictions are explicit hypotheses.

Assume Fine, a common bound E on each marked residue sum modulo 7560 on every eligible half-open dyadic subinterval for all real frequencies through U²ᵖ. Each site occupies exactly one fine slot for that sum. The triangle inequality gives V = 7560 E, deliberately counting even the zero slots. This avoids clipping and uses no endpoint matching. No claim of disjointness between different sample intervals or product factorizations follows.

The exact sufficient budget is

$$15120 R^{10} F^2 E \le 1.$$

Under the remaining size and support hypotheses of TailPower.product, SlotPower.product then gives integrability and the same bound of six times LogMean.constant X for the weighted energy multiplied by R⁹. The tail outside the polynomial band is paid by the existing theorem. The factor 15120 is twice 7560. When R and F are bounded by fixed powers of log U, decay by sufficiently many log powers suffices.

This is a conditional transfer. The external zero-free argument supplying Fine is not formalized here. Neither this result nor the fixed slot decomposition supplies the global W estimate. No principal window, RH, GRH or original cancellation bound is assumed.
