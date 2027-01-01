# From divisor addresses to the Gram test

[GeoGebra origin](OraclePath.md) · [Hand argument and its three assertions](GramReturn.md) · [Original determinant](WeilGram.md)

**Partial formalization.** The implications 3 → 1 → 2 and 3 → a zeta zero-free half-plane now have Lean proofs for the integer prefix formulation. The proposed 2 → 3 argument still requires review. No uniform power saving or square-root estimate follows unconditionally.

## Checked on Nucleus

The three modules use Lean 4.35.0. Import GramLift before either downstream module. Each log includes the source digest, axiom checks and leanchecker result.

| Source | Replay | What the proof supplies |
|---|---|---|
| [GramLift](GramLift.lean) | [26 declarations](GramLift.log) | Exact divisor inversion, strip entries, trace and conditional power transfers |
| [GramDet](GramDet.lean) | [6 declarations](GramDet.log) | Real positive determinant bounds and transfer to both signs of the strip |
| [GramStrip](GramStrip.lean) | [17 declarations](GramStrip.log) | Restore factors 2 and 3, continue the reciprocal by Mellin integration and exclude zeros conditionally |

### Construction and size

Keep the divisor addresses even when their projected 3D coordinates coincide. On positive indices coprime to six through √3 n, use the divisor incidence matrix Z and its Möbius inverse R. Repeated prime powers remain in the index set. The input f is μ restricted to integers coprime to six. The base band is n < x,y ≤ √3 n. The bonus includes exactly 3n² < 2xy ≤ 4n² within that band.

GramLift.inverse and reverse check both inverse identities. GramLift.entry identifies the dilated sums H(a,b) as entries of B = Rᵀ K R. For n ≥ 1 the (1,1) entry is W₀. The trace T = tr(Bᵀ B) sums the squares of all entries. Reading one entry from T spends no additional matching capacity. No disjointness of endpoints across dilations is assumed or deduced.

For the prefix F(m) = ∑_{1≤j≤m} f(j), fixedSaving proves that |F(m)| ≤ C m^(1−d) for all natural m and 0 < d < 1/2 gives T(n) ≤ C′ n^(4−2d). The proof bounds each row by two prefix differences and sums convergent series. The constant is uniform. EntryPower (Lean name entryPower) then bounds every |H(a,b)| by √C′ n^(2−d).

### Determinant

GramDet.sandwich proves for every real t

    1 + t² T ≤ D(t) = det(I + t² Bᵀ B) ≤ exp(t² T).

GramDet.transfer gives |W₀| ≤ L √(C−1) when L > 0, C ≥ 1 and D(1/L) ≤ C. This is the real determinant test. The identification with the complex determinant in WeilGram remains a separate hand step. The lower bound explains the price of using positivity here. A bounded determinant already controls the sum of squares across all dilations. The proof supplies no such upper bound independently.

### Zeta

For 0 ≤ r < 1, prefixStrip assumes |F(m)| ≤ C m^r at every natural m and concludes ζ(s) ≠ 0 when Re s > r. For 0 < r < 1, dyadicStrip instead assumes that bound for |F(m) − F(⌊m/2⌋)|. The proof removes both prime exclusions before continuing the Mellin integral. The analytic portion adapts [the project's regularized zeta and MertensToZetaResidual argument](https://github.com/hypatiaa/arithmetic-fourier-rh/blob/c76cfabc91b9dc6b6c8570e31f05bf784c50670f/Verified.lean#L9930-L10047).

## What still needs proof

To formalize 2 → 3, transfer the small-index bounds to independently moving real scales with rounding errors, certify the diagonal multiplier lower bound including the finite grid, justify the local Fourier inversion and contour shift, then recover a sharp dyadic difference from the smoothed estimate. The last passage from dyadic differences to prefixes is checked in dyadicPrefix. The diagonal W₀ alone does not give the two moving scales used by this argument. A new arithmetic estimate must still supply the saving independently of all three proposed bounds.
