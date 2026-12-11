# The reverse-greedy remainder at tick zero

On December 11, 2026, Nucleus fetched both phase-aware Hall modules and the integer checker from [FVLT commit 31721f1](https://github.com/hypatiaa/FVLT/tree/31721f19f0de8ca05c5269e29ccdcbf93ff6fbb7/Lean/projects/vernier-photon-hall). Both Lean source hashes matched the published receipt. Both modules passed a clean Lean 4.36.0 build and independent kernel check. The checker reconstructed the rank-4 policy-3 edge at 395, and Lean confirmed its exact residual at tick 60,079,105 was one minus the phasor at 48/77 turns. [Independent receipt](INDEPENDENT_REPLAY.txt)

## The matching and the identity

Negative same-sign shells request positive same-sign supply. Consecutive pairs are aligned before band clipping. Supply cells are visited in order. Each cell serves previous-cell demand first and same-cell demand second. The rank priorities use degree followed by rank in the policy-3 graph. The Lean specification orders denominators inside a rank bucket to resolve ties that the count implementation leaves unspecified. It enumerates candidate pairs explicitly and reserves both endpoints of a shell together. An already reserved endpoint cannot be used twice. The specification includes same-rank service above rank 10 without a fixed rank-array limit. A machine-checked equivalence with the optimized C++ program is outside this replay.

Let $U_X$ contain every unused active denominator. This includes boundary denominators and opposite-sign shells that were never offered as demand or supply. At tick zero every phase weight is one. The matched difference in the published signed-band decomposition vanishes term by term. Lean then gives the identity

$$
\sum_{q\in U_X}\mu(q)
=\sum_{X/2<q\le X,\,(q,6)=1}\mu(q)=V(X).
$$

This holds for every $X$, including empty bands. The right side allows squareful denominators because their weight is zero. [Endpoint reservation and reverse-greedy specification](ReverseGreedyZero.lean#L117) · [Band identity](ReverseGreedyZero.lean#L137)

## How far the estimate goes

If a matching removes $m$ positive and $m$ negative shells, its unsigned losses depend on $m$. Their signed difference is exactly $(P-m)-(N-m)=P-N$. With shell weights restored the signed band is $2(P-N)+B$, including the boundary $B$. Optimizing or reordering the matching can improve the unsigned certificate while leaving this signed difference fixed.

The unconditional envelope proved here is $|V(X)|\le X-\lfloor X/2\rfloor$. It implies a bound of the desired shape when $\varepsilon\ge 1/2$. For $0<\varepsilon<1/2$ this envelope gives no asymptotic power saving. Lean proves that a uniform square-root-with-loss estimate for the signed reverse-greedy remainder is equivalent to the same estimate for the original band. Any further saving must use arithmetic information about where the positive and negative endpoints lie. [Envelope](ReverseGreedyZero.lean#L148) · [Exact equivalence](ReverseGreedyZero.lean#L166)

One stronger sufficient approach is to bound both unused sign populations at square-root scale on the same matching. On the reverse sweep this requires control of the previous demand left after actual service, fresh compatible positive supply, and the remaining positive population. Simply bounding the negative queues ignores the reverse population correction. A signed approach could instead bound the difference of the two losses directly. The universal estimate in the small-loss range remains open here. The derivation uses no RH, GRH, principal-window bound, or independent cancellation hypothesis.

## Reproduce

Run `python -B replay.py` to check the published handoff on Nucleus. Run `python -B replay.py --extra` to build the reverse-greedy module on top of the same pinned sources. Both runs fetch the sources into new scratch directories. The driver requires the pinned PhysLib checkout on Nucleus and records a receipt only after all requested checks succeed. [Joined replay](REVERSE_GREEDY_REPLAY.txt)
