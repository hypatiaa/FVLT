# Tensor geometry in FVLT

The mean-width arguments come from OpenAI’s *Euclidean geometry in the asymptotic spectrum of tensors*, November 24, 2026. The FVLT code formalizes the finite arithmetic steps in the applications below. The links pin the upstream credit to revision `3344da59991ed94f9ba711217b29c1d760badfa6`. [Paper and Lean scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/README.md)

## Multiplying divisor boxes

Fix one unit Euclidean axis for every prime in the two shells. For a positive integer \(N\), the divisor exponents then form the integer box

\[
B_N=\prod_p\{0,\ldots,v_p(N)\}.
\]

The boxes satisfy \(B_{AB}=B_A+B_B\), where the right-hand side is the set of all vector sums. For each coordinate \(z_p\), put \(x_p=\min(z_p,v_p(A))\) and \(y_p=z_p-x_p\). The bound \(z_p\le v_p(A)+v_p(B)\) gives \(y_p\le v_p(B)\). This construction handles common prime directions, too.

OpenAI’s `meanWidth_add` applies in these common Euclidean coordinates. It makes the segment-normalized width additive under multiplication for every pair of positive shells. Their convex-hull lemma lets us compute the width from the corner set. By applying both laws to the coordinate segments, \(W(B_N)=\sum_p v_p(N)\). The FVLT Factorial Oracle returned widths \(7,3,10\) for \(720,1001,720720\), and \(8\) for \(1440=720\cdot2\). [OpenAI’s additivity and convex-hull lemmas](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/MinkowskiSupport.lean#L82)

## Reading a signed denominator walk

For integers \(X\ge1\), write \(L=\lfloor X/2\rfloor\) and

\[
S_X(y)=\sum_{\substack{L<n\le y\\(n,6)=1}}\mu(n),\qquad L\le y\le X.
\]

The state at \(y=L\) is zero. Let \(m_X\) and \(M_X\) be the minimum and maximum of the running sums. The normalized mean width of the finite set of running sums, viewed in \(\mathbb R\), is \(M_X-m_X\). The two endpoints give this distance by `meanWidth_pair`, and all other running sums lie in their convex hull. Because \(m_X\le0\le M_X\), every running sum satisfies

\[
|S_X(y)|\le M_X-m_X.
\]

An upper bound \(M_X-m_X\ll_\varepsilon X^{1/2+\varepsilon}\) uniform in \(X\) would give the square-root bound for every prefix and in particular for the endpoint \(V(X)=S_X(X)\). The analytic width estimate is open. The existing Farey route also has a separate open estimate for a weighted twisted second moment over growing denominators. [OpenAI’s segment normalization](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean#L81) · [Open Farey estimate](https://github.com/hypatiaa/FVLT/blob/78d9db4854527f3176f3cd542ee1dfbff31eabde/Lean/projects/composite-farey-loss/REPORT.md#L189)

## Lean replay and attribution

The FVLT file is an independent adaptation of the two credited geometric arguments. `divisorExponentBox_mul` and `divisorAxisWidthSum_mul` prove the finite box and unit-axis-sum identities. `abs_signedPrefix_le_oscillation` bounds every prefix, and `exists_signedPrefix_sub_eq_oscillation` proves that the oscillation is attained by a pair of prefixes. The identification of geometric width with those readings uses the linked OpenAI lemmas.

Nucleus compiled the file with warnings as errors and strictly replayed 19 target constants against Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit found zero unsafe or partial declarations. The axioms are `propext`, `Classical.choice`, and `Quot.sound`. [FVLT Lean](GeometryTransfer.lean) · [Build log](GeometryTransfer.build.log) · [Kernel receipt](GeometryTransfer.kernel.json) · [Checksums](SHA256SUMS.txt)

## Related geometry

[Zeno of Sidon and Euclid's fourth postulate](zeno/README.md) compares two notions of angle congruence and gives a separate incidence counterexample.
