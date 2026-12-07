# Gaussian kernel for the marked period pairing

7 December 2026. The Gaussian calculation and the adjoint step passed on Scout. The source-specific identification of the marked theta coefficient remains open. No RH or GRH assumptions enter the replay.

## The phase-preserving kernel

Use the standard complex Gaussian already used in the staircase QR replay. On any finite collection of its independent coordinates, Lean proves

\[
\mathbb E\,\overline{Z^\alpha}Z^\beta
=\mathbf 1_{\alpha=\beta}\prod_i\alpha_i!.
\]

The scalar proof uses rotation by a unit complex number whose power at the difference of exponents is minus one. The diagonal follows from the scalar Gamma integral. The product calculation then proves the full Hermitian Fischer formula for two arbitrary complex polynomials. These polynomials can use all ambient rows, including rows outside the leading block that defines the radial mark. [Gaussian mixed polynomial pairing](GaussianFischer.lean#L73)

For a nonnegative weight \(w\), the mixed integrand is \(w\overline{P}Q\). Lean also proves integrability from measurable tests and the two weighted diagonal integrability bounds. With the actual staircase polynomial and centered QR insertion, the normalized entry between \(P\) and \(cP\) is \(c\) times the existing Gamma ratio. Choosing \(c=i\) preserves a purely imaginary phase. This specialization uses the source-derived staircase arithmetic and the already replayed ambient Gaussian theorem. [Exact staircase specialization](MarkedGaussian.lean#L80)

Unweighted orthogonality alone cannot diagonalize a marked pairing. On a standard Gaussian two-by-two matrix, put \(A=Z_{11}Z_{22}\) and \(B=Z_{12}Z_{21}\). Lean checks that \(\mathbb E[\overline A B]=0\) while \(\mathbb E[|A-B|^2\overline A B]=-1\). The control uses the squared determinant as a weight. It illustrates the danger of replacing a full marked Gram matrix with the highest-weight diagonal. [Determinant control](DeterminantMixing.lean#L27)

## The first missing lemma in the actual period lift

The pinned source evaluates \(\langle\zeta,\operatorname{periodLift}_j y\rangle\) by summing over choices and integrating the product of \(y\), \(\operatorname{choiceFn}\), and \(\operatorname{thetaKernelPairing}\) on the original quotient, with an outer factor \(\operatorname{glueFactor}\). Its adjoint identity moves \(\operatorname{glue}\) to the probe. The new replay proves this transport with the same outer factors and measure if the input kernels agree almost everywhere. [Pinned period formula and seesaw](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/GluingMaps.lean#L1004-L1017) · [Checked adjoint transport](MarkedGaussian.lean#L104)

The exact comparison to target is on a single class and a single Weyl basis coordinate, before the quotient integral. Write \(b_a\) for a \(\operatorname{nablaBasis}\) polynomial, \(k_{g,c}\) for the class kernel vector with its conjugation oriented so the pairing is conjugate-linear in the probe, and \(H\) for the hook number in \(\operatorname{fockPairing\_toPoly\_toPoly}\). On the same marked datum and in the source's holomorphic coordinates, prove

\[
\ell^\eta_{g,c}(\operatorname{fockLetters} b_a)
= H^{-1}\,\mathbb E\big[
I_\eta(Z)\,\overline{b_a(Z)}\,(\operatorname{toPoly} k_{g,c})(Z)
\big].
\]

Here \(\ell^\eta_{g,c}\) is the coefficient obtained by implementing the mark on the upstream real Weil datum in \(\operatorname{modDatum}\), with its finite inclusion indicator and Weil character phases fixed. This asks for an independent identification with the radial insertion \(I_\eta\). Defining the source functional by the Gaussian integral would leave that identification unproved. In particular, multiplying by a real QR weight need not preserve the holomorphic Fock polynomial sector. One must identify the correct compression or extension in the original real model. The upstream proof already uses a probe supported on one class to isolate one such polynomial coordinate. [Pointwise theta kernel](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/ProductsSpan.lean#L810-L831) · [Source coordinate probe](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/New/OneLift/ComparisonOperator/ProductsSpan.lean#L923-L931) · [Hook normalization](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/Lib/GLn/SchurModule/GramMatrix.lean#L193-L197) · [Actual real and finite datum](https://github.com/leanprover-community/riemann-hypothesis/blob/c5a6c91c7753bcd3e11563c6637b538ecf31b89c/src/Lib/Weil/DualPair/Defs.lean#L276-L293)

The Scout replay checked the standalone port. Direct import of the pinned upstream proof still needs its Lean 4.37.0-rc1 environment. The determinant and integral-place bounds on the common tuple remain downstream of the marked coefficient identity.

## Proof Atlas placement

In the screenshot of “Hook-RH · Fock, Gram, and covolume,” the Gamma node feeds the orange “Identify the actual periods…” node. The checked Gaussian Fischer pairing and the exact staircase phase readout belong between those two. The orange node still represents the Weil-data identification on a class coordinate. The covolume node is downstream and receives no new bound from this replay.

[Scout kernel and axiom receipt](SCOUT_REPLAY.txt)
