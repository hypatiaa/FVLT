# Hook-RH archimedean Mellin bridge

6 December 2026. The starting statement is
[`ArchimedeanMellinBridge`](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Complements/RelativeFockBridge.lean#L69)
at Hook-RH commit `4538757eb0ba0c5b9de6cdaca481639cc2c12858`.
We used no RH or GRH assumptions.

## Lean results

| Module | Statement and scope |
| --- | --- |
| [ScalarGaussianQR.lean](ScalarGaussianQR.lean) | For the complex probability density `exp(-‖z‖²)/π`, the moment of `‖z^B‖² (‖z‖²)^t` is integrable and equals Γ(B+1+t) for B+1+t > 0. Setting t=0 gives the normalizing mass. |
| [RankOneMellinBridge.lean](RankOneMellinBridge.lean) | `archimedeanMellinBridge_rankOne` proves the complete upstream statement for q=1, with independent complex Gaussians at every place and the actual rank-one staircase monomial. |
| [QRLeadingMinor.lean](QRLeadingMinor.lean) | For any upper-triangular R, the squared norm of the staircase at QR splits into the angular weight at Q and one power of each squared diagonal. At bottom-to-top index u that power is B+u(Δ−1). |
| [ArchimedeanGammaMoments.lean](ArchimedeanGammaMoments.lean) | The Gamma law has an integrable real Mellin moment Γ(a+t)/Γ(a) for a+t > 0. Fubini gives the tower formula. The weighted radial pushforward plus positive mass implies the exact upstream statement. |
| [BartlettMellinBridge.lean](BartlettMellinBridge.lean) | The stronger reduction starts with the **unweighted** product law for angular coordinates and squared diagonals, and the squared staircase factorization. It proves integrability, exact normalization, and the tower formula. |
| [StaircaseQRMellin.lean](StaircaseQRMellin.lean) | Joins the deterministic upper-triangular calculation directly to the Bartlett consumer for the concrete staircase at every place. The input is the unweighted joint law and the actual QR coordinates, with the positive angular integral. |
| [PeriodProbe.lean](PeriodProbe.lean) | For any injective complex-linear T and nonzero y, the probe ζ=iTy gives a coefficient with strictly negative imaginary part. |

The radial calculation at index u is

\[
\frac{\mathbb E_{R\sim\Gamma(u+1,1)} R^{B+u(\Delta-1)+\tilde\eta}}
     {\mathbb E_{R\sim\Gamma(u+1,1)} R^{B+u(\Delta-1)}} =
\frac{\Gamma(B+1+\Delta u+\tilde\eta)}
     {\Gamma(B+1+\Delta u)}.
\]

Here R denotes the **squared** diagonal, and the displayed radial exponent uses
the actual staircase range Δ≥1. The angular integral fits as one common positive
factor in the numerator and denominator. Hook-RH already proves the actual
column counts and identifies the polynomial over the integers. Its Gaussian
realization still needs the complex evaluation on the leading block at each
place. [Actual column counts](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Rewrite/InfinitePlaces/StaircaseColumns.lean#L35)
· [Actual polynomial reduction](https://github.com/DataDotFoundation/Hook-RH/blob/4538757eb0ba0c5b9de6cdaca481639cc2c12858/HookRH/Rewrite/InfinitePlaces/Bridge.lean#L162)

## First missing higher-rank Lean lemma

Construct the almost-everywhere positive-diagonal QR coordinates on the actual
complex matrix Gaussian and prove the following **joint** pushforward at q≥2:

\[
(Q,(|R_{ii}|^2)_i)_*\mu_{\rm Ginibre} =
\operatorname{Haar}_{U(q)}\otimes
\bigotimes_{i=0}^{q-1}\operatorname{Gamma}(q-i,1).
\]

The input density is π⁻¹e^{−|z|²} for each complex entry. In the proof on paper,
conditional on the previous columns, the orthogonal residual of column i is
standard complex Gaussian in dimension q−i. Its squared length is a sum of q−i
independent rate-one exponentials. Its conditional law is independent of the
previous columns, giving the product law of the radii. Left unitary invariance
with the positive diagonal fixed makes the law of Q Haar and independent of the
radii. The first formal step is to construct this measurable QR on the full-measure
invertible set, then prove the joint law with these normalizations. Applying the
Lean reduction also requires the complex leading-block transport and positivity
of the angular integral for the real staircase. This positivity holds on paper
by continuity and the nonzero polynomial value at the identity. [Positive-diagonal Gaussian QR and Haar independence](https://www.ams.org/notices/200705/fea-mezzadri-web.pdf#page=6)

## The exact period comparison

The actual `inner_periodLift` pairs a marked source form y with a probe tuple ζ.
Each coefficient is a quotient integral of y times `choiceFn` times
`thetaKernelPairing`, weighted by the corresponding `glueFactor`.
The checked upstream seesaw gives
`twistFactor • glue.adjoint ∘ₗ goodLift = periodLift`.
It identifies the two automorphic presentations of the target coefficient.
[Pinned source](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L999)

The scalar moment is real. For y ≠ 0, upstream injectivity gives w = periodLift(y) ≠ 0.
Using ζ = i w yields −i‖w‖², by the replayed `PeriodProbe` lemma. An
identification on the full marked family therefore needs a coefficient-valued
kernel with the complex dependence on both y and ζ. Its required equality is
with the right side of `inner_periodLift`, including every actual choice,
quotient weight, and gluing scalar. The seesaw then gives the comparison for
`glue.adjoint` on the image of `goodLift`. Extending the result to the full
projected gluing determinant for the covolume argument also needs control of
the span, determinant distortion, and the common integral lattices. This
specialization was traced in source. The marked automorphic kernel equality
remains open. [Exact pairing and seesaw](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L1004)
· [Injectivity](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L1034)

## Replay

[Scout receipt](SCOUT_REPLAY.txt) records Lean 4.35.0, Mathlib `56a00585`,
the source hashes, compilation, `leanchecker`, and axioms. The
[staircase-join receipt](SCOUT_QR_JOIN_REPLAY.txt) covers the ninth module. The two
Hook-RH interface files retain their upstream notice. The standalone
bridge changes the import path for the replay. The replay uses this
self-contained subset of the pinned Hook-RH sources and Mathlib.
