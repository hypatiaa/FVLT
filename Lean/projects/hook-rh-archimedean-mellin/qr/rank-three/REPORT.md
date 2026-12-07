# Rank-three complex Gaussian QR

7 December 2026. This reuses the [checked rank-two law](../rank-two/REPORT.md) and the [Hook-RH Mellin interface](../../REPORT.md). All statements are independent of RH and GRH.

## Result

Let \(Z\) have nine independent complex entries with density \(\pi^{-1}e^{-|z|^2}\). The Lean construction gives the actual positive-diagonal QR factorization \(Z=QR\) almost surely. The joint law in bottom-to-top order is

\[
(Q,((|R_{33}|^2,|R_{22}|^2),|R_{11}|^2))
\ \sim\ \mathrm{Haar}_{U(3)}\otimes
  ((\Gamma(1,1)\otimes\Gamma(2,1))\otimes\Gamma(3,1)).
\]

The matrix subscripts in this formula are one-based. All rates are one. The grouping matches the existing rank-two law for the two lower pivots. [Joint theorem and almost-sure QR statement](QR3JointLaw.lean)

## What the measurable frame does

- [QR3Frame.lean](QR3Frame.lean) uses complex Givens rotations with measurable pivot cases. For \(x\ne0\), the first column of its unitary frame is \(x/\|x\|\). The remaining columns are an orthonormal basis of \(x^\perp\). The frame returns the identity at zero.
- [GaussianPiRotation.lean](GaussianPiRotation.lean) proves that every fixed finite-dimensional unitary preserves the product complex Gaussian. This uses the finite product density, its dependence on the squared Euclidean norm, and preservation of volume by an isometry.
- [ResidualGaussianThree.lean](ResidualGaussianThree.lean) separates the head coordinate from the two coordinates in \(x^\perp\). [The conditional theorem](QR3JointLaw.lean) applies unitary invariance with \(x\) fixed, then applies the same map to each of the two independent remaining columns. Their residual pair has exactly the checked \(2\times2\) Ginibre law for each fixed \(x\), and the product pushforward proves that it is independent of \(x\).
- [GammaThree.lean](GammaThree.lean) computes the convolution of rate-one Gamma shapes two and one. The first-column squared norm therefore has shape three. The rank-two law supplies the two lower shapes and, with the product pushforward, independence of all three pivots.
- [QR3Block.lean](QR3Block.lean) inserts the residual QR into the original frame and proves the factorization, triangularity, and positivity when the pivots are nonzero. The joint law proof shows that these pivots are nonzero almost surely.
- [PositiveQR.lean](PositiveQR.lean) proves uniqueness of positive-diagonal complex QR for matrices of arbitrary finite size. Applied in rank three, uniqueness gives left-unitary equivariance of the constructed factors on regular inputs. The compactness proof in [UnitaryThreeCompact.lean](UnitaryThreeCompact.lean) lets the checked Haar tensorization identify the angular law and its independence from the pivots.

The positive-diagonal convention is the one used in [Mezzadri’s Gaussian QR construction](https://www.ams.org/notices/200705/fea-mezzadri-web.pdf#page=6).

## Independent finite check with FVLT Fourier

The live [GramPairing readout](FVLT_GRAM_EXAMPLE.json) checks the rational unitary frame with first column \((1,2,2)/3\). The tool returned the zero matrix for \(Q^*Q-I\), with transporter rank three. The triangular input has pivots \(3,5,7\), hence squared pivots \(49,25,9\) in the bottom-to-top law. The finite example illustrates the frame isometry. The distribution theorem follows from the measure proofs above.

## Replay and remaining scope

The [Scout receipt](SCOUT_REPLAY.txt) contains the warnings-as-errors build, source hashes, kernel checks, and axiom queries. It uses Lean 4.35.0 and the cached Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Compile in the order recorded there with the rank-two and archimedean Mellin packages also on the Lean import path.

The stated rank-three law is complete. For an all-rank theorem, the first new Lean construction is a measurable unitary completion of the first column for every finite dimension so the conditional residual proof can recurse uniformly. Finite-dimensional Gaussian invariance, the product-law step, Haar tensorization, and positive QR uniqueness already have general interfaces. The separate automorphic identification with marked periodLift and glue coefficients remains open.
