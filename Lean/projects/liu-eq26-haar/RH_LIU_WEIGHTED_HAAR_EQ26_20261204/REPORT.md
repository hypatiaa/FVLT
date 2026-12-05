# Liu (26)–(28) — Weighted Haar charts and terminal modulus

This package lifts the residue-digit count to Haar on normalized charts, proves the weighted cylinder identity on split Hermitian pivot charts, and computes the additive Haar Jacobian of the semilocal terminal coordinate. The Lean arguments use no RH or GRH hypothesis. The first remaining source-specific identification is stated below.

## The digit lift and the weighted chart

For a translated, rescaled polynomial chart with a unit derivative coefficient, the checked affine residue equation gives one target digit per \(q_v\) choices. `DigitCylinderMass` proves the corresponding Haar statement. Translation gives identical masses to same-depth input boxes, and the equal child counts give the preimage mass at every depth. Equality on the residue cylinders gives equality of the pushed-forward and target measures when those cylinders generate the target Borel structure and the finite total masses agree. [Digit-to-Haar theorem](DigitCylinderMass.lean#L328)

At the split marked places one can also integrate an arbitrary weight directly. The Hermitian norm in the split coordinates is the vector–covector pairing \(\sum_i x_i y_i\). If \(x_i\ne0\), remove \(y_i\) from the vector and retain the product Haar on the remaining coordinates. At parameter \(x\), write the norm as \(a(x)u+b(x)\). The inverse is \(u=(s-b(x))/a(x)\). The weighted pushforward density is

\[
g(s)=\int \Delta(a(x)^{-1})\,F\!\left(x,\frac{s-b(x)}{a(x)}\right)\,dx,
\]

where \(\Delta\) is Mathlib’s additive Haar modulus. Lean proves the weighted cylinder identity using this density, with absolute integrability after substitution derived from the original weight and measurability of the solved weight. For compact step weights the density is locally constant near a regular target. The finite chart assembly constructs disjoint compact-open pieces near that target and adds their weighted pushforwards. This covers the use of \(F_t\) once its genuine marked coordinates and original Haar measures are supplied to the chart theorems. [Weighted chart](SplitWeightedHaar.lean) · [Finite chart assembly](WeightedChartAssembly.lean)

## The terminal factor

In the change from the marked glued basis to the signature basis, Liu’s exceptional two-by-two block has determinant \(\bar\pi/\pi\). Its product modulus is one because conjugation permutes the places of \(T\). With \(\pi\bar\pi=N\), the terminal coordinate of \(e(t,x)\) is \(w=-\bar\pi^{-1}t\). Adding that coordinate shifts the residual norm to \(t\bar t/N-N\), and the source pivot factor stays the same. Lean checks the determinant and this pivot identity. It also proves the Jacobian on the actual product of local additive Haar measures: \(dw=\operatorname{md}_T(\pi)^{-1}dt\) in those coordinates. [Marked determinant and modulus](TerminalModulus.lean) · [Product Haar Jacobian](TerminalProductHaar.lean) · [Liu §10.4, p. 80](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=80)

The arithmetic computation is \(\operatorname{md}_T(\pi)^2=\operatorname{md}_T(\pi\bar\pi)=N^{-2f}\). Here the \(2f\) places above the completely split prime \(N\) each contribute \(N^{-1}\), and \(N\) contributes unit modulus elsewhere in \(T\). The local volume calculation uses the \(N\) residue cosets of \(N\mathcal O_v\) in \(\mathcal O_v\); the Lean theorem takes the identified local modulus values, split-place count, and conjugation comparison as inputs. Positivity gives \(\operatorname{md}_T(\pi)=N^{-f}\). After extracting the original terminal density with respect to \(dt\), the weighted integral relation is therefore \(\int\Psi_t(e(t,x))\,d\nu_{\beta,T}(x)=N^{-f}Q_t\). [Exact semilocal factor](TerminalModulus.lean#L132) · [Weighted integral conversion](TerminalModulus.lean#L179) · [Liu §13.3, p. 135](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=135)

## Exact remaining Lean lemma

Let \(dQ_{\varrho,t}\) be the fixed-\(t\) disintegration of the top quadric measure built from the original unitary floor Haar of §10.2, with respect to Liu’s \(dt\). Write \(\operatorname{pr}_{X_0}e(t,x)=x\). For the live marked chart family, the remaining comparison is

\[
(\operatorname{pr}_{X_0})_*dQ_{\varrho,t}
=\operatorname{md}_T(\pi)^{-1}\,d\nu_{t\bar t/N-N,T}.
\]

The proof must identify the original top orbit quotient Haar with the product norm-slice gauge in the same glued coordinates, using the trace-one normalization and the matching compact stabilizer Haar. It must then instantiate the local product measures and weighted chart compactness with Liu’s marked data. The package proves the digit lift, weighted chart integration, regular-locus partition, and the last-coordinate scalar used in this equality. Its weighted integral theorem applies once the equality is supplied. The subsequent rank-one Weil mean over the marked classes is still a separate step in (26). [Original floor measures](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=76) · [Input to the existing Fourier inversion](../RH_LIU_NORMALIZED_DENSITY_EQ26_20261204/FiniteFibreInversion.lean#L113)

## Nucleus replay

The package uses Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The sources compiled with warnings treated as errors. Independent kernel replay checked all **78 declarations** and found zero unsafe or partial constants. The axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The local SHA-256 manifest pins the source and kernel receipts.

| Module | Checked declarations | Kernel receipt |
| --- | ---: | --- |
| `DigitCylinderMass` | 25 | [PASS](evidence/DigitCylinderMass.kernel.json) |
| `SplitWeightedHaar` | 14 | [PASS](evidence/SplitWeightedHaar.kernel.json) |
| `TerminalModulus` | 32 | [PASS](evidence/TerminalModulus.kernel.json) |
| `TerminalProductHaar` | 2 | [PASS](evidence/TerminalProductHaar.kernel.json) |
| `WeightedChartAssembly` | 5 | [PASS](evidence/WeightedChartAssembly.kernel.json) |
