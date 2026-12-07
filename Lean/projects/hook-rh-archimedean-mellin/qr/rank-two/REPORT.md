# The rank-two complex Gaussian QR law

7 December 2026. This proves the next distribution step after the
[Hook-RH Mellin bridge](../../REPORT.md).
The proof uses no RH or GRH inputs.

## Exact theorem

Let the two columns have four independent complex entries with density
\(\pi^{-1}\exp(-|z|^2)\) relative to planar Lebesgue measure.
Lean constructs the measurable unitary factor on this input, uses the identity
on the null exceptional set, and proves almost-sure positive-diagonal QR
factorization on the original matrix. The theorem
`RelativeFock.qr2_joint_haar_gamma` identifies the pushforward law of
\((Q,|R_{22}|^2,|R_{11}|^2)\) as

\[
\mathrm{Haar}_{U(2)}\otimes\Gamma(1,1)\otimes\Gamma(2,1).
\]

Here \(R_{11}\) and \(R_{22}\) use one-based matrix indices. The Gamma variables
are listed in Hook-RH’s bottom-to-top order, and both rates are one. All three
coordinates are jointly independent.

## Proof path

1. [GaussianRadius.lean](GaussianRadius.lean) applies planar polar coordinates and the substitution \(t=r^2\). This proves the squared-modulus pushforward as an equality of measures.
2. [GammaTwo.lean](GammaTwo.lean) evaluates the convolution of two rate-one exponentials. This gives the first-column squared radius its shape two.
3. [QR2Geometry.lean](QR2Geometry.lean) constructs the two-column factorization, gives its left-unitary equivariance off the exceptional set, and identifies the residual as one coordinate in the adjoint of a unitary frame. The final version uses Mathlib’s canonical measurable space on matrices.
4. [GaussianRotation.lean](GaussianRotation.lean) derives unitary invariance of the two-entry Gaussian from preservation of Euclidean volume and of the norm-dependent density.
5. [QR2DiagonalLaw.lean](QR2DiagonalLaw.lean) fixes the first column and uses that invariance on the second. The residual has the scalar Gaussian law for every first column with nonzero radius. Tonelli gives the joint law of the radii and proves that the exceptional pivots are null.
6. [UnitaryTwoCompact.lean](UnitaryTwoCompact.lean) proves compactness of \(U(2)\) using the closed unitary condition and the entrywise unit disks. [HaarTensorization.lean](HaarTensorization.lean) proves that invariance under left translation of one coordinate forces that coordinate to have normalized Haar measure independently of the other coordinate. It applies Haar uniqueness to slices of the joint measure.
7. [QR2JointLaw.lean](QR2JointLaw.lean) applies left-equivariance to the regular Gaussian inputs, uses unitary invariance of both original columns, and identifies the second marginal with the replayed diagonal law.

The geometric argument follows the positive-diagonal convention in [Francesco Mezzadri’s account](https://www.ams.org/notices/200705/fea-mezzadri-web.pdf#page=6).

## Where the bridge continues

Rank two is closed at the distribution step. It supplies the unweighted
one-place law required by the staircase Mellin theorem at this rank.
The all-rank Lean extension needs a measurable construction of the
orthogonal residual frame at each column and the conditional complex
Gaussian law on its orthogonal complement. The marked `periodLift` and
`glue` coefficient comparison is a further mathematical step.
This package has no Möbius sign or Hall estimate input.

## Replay on Scout

[SCOUT_REPLAY.txt](SCOUT_REPLAY.txt) gives hashes, warnings-as-errors
compilation, independent kernel checks, and axiom queries. The cached
Mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`, with
Lean `4.35.0`. The only project import outside this folder is
`ScalarGaussianQR` and its dependencies in the previously replayed
[archimedean Mellin package](../..).
Compile in the order printed in the receipt, with the prior package and
Mathlib modules on `LEAN_PATH`.
