# The all-rank complex Gaussian QR law

7 December 2026. This closes the distribution step left open in the [Hook-RH Mellin interface](../../REPORT.md). The formalization uses no RH or GRH assumptions.

## Exact statements

For every \(n\), the input matrix has \(n^2\) independent complex entries with planar density \(\pi^{-1}\exp(-|z|^2)\). Lean constructs a measurable pair of recursive factors and proves that they give the actual QR of the matrix with upper-triangular \(R\) and real positive pivots almost surely.

The joint pushforward of \(Q\) and the squared diagonal of \(R\) is normalized Haar measure on \(U(n)\) times the product of the \(n\) Gamma laws. In one-based top-to-bottom order the \(i\)-th shape is \(n-i+1\) and every rate is one. The pivot laws are jointly independent and independent of \(Q\). [AllRankJointLaw.lean](AllRankJointLaw.lean)

## Measurable completion and recursion

1. For a nonzero first column \(x\), set \(u=x/\|x\|\) and \(v=e_0-u\) with zero-based indices. When \(u\ne e_0\) the frame is

   \[
   U=I-\frac{vv^*}{1-\overline{u_0}}.
   \]

   Lean proves the denominator can vanish only in the \(u=e_0\) branch. The frame is unitary and sends \(e_0\) to \(u\), and the exceptional branch can use the identity. At \(x=0\) it also uses the identity. The whole finite-dimensional map is measurable. [QRAllFrame.lean](QRAllFrame.lean)

2. With the first column fixed, apply the adjoint frame to every remaining column and delete the head coordinate. The remaining columns have the standard lower-dimensional product Gaussian law for every fixed first column. Tonelli turns this fibrewise law into independence of the residual input and the first column. This uses finite-dimensional unitary Gaussian invariance from the verified rank-three package. [RecursiveResidual.lean](RecursiveResidual.lean)

3. The first squared pivot is a sum of \(n\) independent rate-one exponentials, with law \(\Gamma(n,1)\). The remaining pivots come from the smaller matrix. The measure-preserving column split and the Gamma convolution proof give the product law by induction, including the empty base case. The laws give strict positivity almost surely. [GaussianPiRadius.lean](GaussianPiRadius.lean) · [RecursivePivots.lean](RecursivePivots.lean)

4. Assemble the lower-rank QR into the original unitary frame and upper block. This gives measurable factors with upper-triangular \(R\), and their product equals the original matrix wherever the computed diagonal is positive. [AllRankQRBlock.lean](AllRankQRBlock.lean) · [RecursiveFactors.lean](RecursiveFactors.lean)

5. Uniqueness of positive QR gives left equivariance after rotating the input, since the actual input law is unitary invariant. The joint law is therefore invariant under left translation of only its unitary coordinate. The normalized Haar slice argument splits off this coordinate from the known pivot marginal. The same theorem identifies the conditional QR law of the residual input at every smaller rank. [AllRankJointLaw.lean](AllRankJointLaw.lean)

The positive-diagonal convention and Haar invariance argument are classical. [Mezzadri’s Gaussian QR account](https://arxiv.org/abs/math-ph/0609050)

## Replay and scope

[Scout replay](SCOUT_REPLAY.txt) gives source hashes, warnings-as-errors builds, kernel checks, and axiom queries. The replay used Lean 4.35.0 and Mathlib commit 56a005855ea17e0b0958f73ec801ae140b0a1679. Compile in the order printed in the receipt with the local rank-three, rank-two, and archimedean Mellin packages on the Lean import path.

The all-rank law covers the unitary factor and all squared diagonal entries. The marked complex period kernel and determinant comparison are separate open inputs to the automorphic application. [Mellin and period comparison](../../REPORT.md)

The separately requested rank-three theorem and its rank-two prerequisite are published in FVLT at [commit 7f283b5](https://github.com/hypatiaa/FVLT/tree/7f283b57b40bc7f4bcdd0528d5b960f93aeaa667/Lean/projects/hook-rh-archimedean-mellin/qr), with a replay entry point.
