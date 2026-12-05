# Liu (26) and (28) — Local density and varying last entries

Four new Lean modules passed independent kernel replay on Nucleus. The comparison over any finite set of positive last entries is formalized. Its remaining inputs are the marked local fibre identification and the rank-one Weil average on Liu’s original test. No RH or GRH hypothesis occurs in the new proofs.

## Local calculation

Use the norm-value Haar assigning mass one to the local fixed integer ring \(\mathcal O_v\) and the dual Haar assigning mass one to the integral skew box. Let \(\psi_m\) be Liu’s different-normalized character of the quadratic algebra, \(\bar b=-b\), and choose an integral \(\tau\) with \(\tau+\bar\tau=1\). The identity

\[
\tau b(a+\bar a)-ba=\tau b\bar a+\overline{\tau b\bar a}
\]

makes the two tests identical because \(\psi_m\) is trivial on traces. With the different-normalized self-duality of the integer ring as input, Lean identifies the annihilator in the skew coordinates. For the standard Hermitian box it also proves the coordinatewise test by choosing a vector supported on one coordinate. This argument applies at residue characteristic two. For the split integral algebra one can take \(\tau=(1,0)\). For an unramified quadratic extension one can lift a residue element of trace one and divide by its unit trace. [Skew pairing and conductor](SkewFrequencyDuality.lean)

Write \(G_v(b)\) for the normalized integral of the norm phase on the rank-\(k\) vector box. Lean carries out the Haar Weyl square. The difference variable \(d\) leaves a linear character whose integral vanishes off the conductor set \(bd\in R_v^k\). At skew valuation \(-j\), the additive index is \(q_v^{2j}\) per quadratic coordinate. The split and unramified quadratic cases both have rank two over the fixed local ring. Consequently the normalized Haar mass of the conductor is \(q_v^{-2jk}\). The rank-one skew frequency box grows by \(q_v\) per step, giving shell mass \((1-q_v^{-1})q_v^j\). Applying these volume inputs in Lean gives

\[
|G_v(b)|^2\le q_v^{-2jk},\qquad
\int_{\operatorname{val}(b)=-j}|G_v(b)|\,db\le (1-q_v^{-1})q_v^{-j(k-1)}.
\]

The geometric series, including the integral unit box, is bounded by \((1-q_v^{-(k-1)})^{-1}\). The module proves the bound for compact Haar directly, alongside a finite-quotient version. The actual local volume and index identifications are still inputs. [Haar squaring and shell bound](FiniteDensityShell.lean) · [Liu §13.3, p. 134](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=134)

At a marked place take the norm cylinder \(I_m=\beta_v+\varpi_v^m\mathcal O_v\) and its dual frequency box. The compact-box character integral is zero off the cylinder and is the box mass on the cylinder. Fubini on that single box produces the weighted cylinder mass divided by \(\mu_{\rm val}(I_m)\). Absolute integrability of the **inner Fourier transform as a function of frequency** justifies the limit of expanding frequency boxes. A separate Lean theorem proves convergence of normalized cylinder averages to the value of a continuous density. These statements combine in `fibre_density_eq_fourier_of_pushforward`. [Finite Fourier inversion](FiniteFibreInversion.lean#L113)

## Normalization in the comparison

The earlier Lean theorem computes the real pushforward for squared norm using ordinary Euclidean volume. In complex dimension \(k\), the fibre density at a positive \(\beta_v\) is \(\pi^k\beta_v^{k-1}/(k-1)!\). A new lemma produces a smooth compactly supported test equal to one on this fibre, so the positive real norm sphere can be tested with the compact-support convention of the upstream Lean theorem. [Real pushforward](../RH_LIU_NORM_FIBRE_STEP1_20261204/LiuRealNormFibre.lean) · [Compact real test](NormalizedComparison.lean#L32)

The class weights give \(d_C\), and the covolume-one norm-value frequency measure contributes \(\sqrt{|D_{F_0}|}=|D_E|^{1/4}\). The latter converts the measure that gives the finite inverse different mass one. With \(\beta_v=(|\Phi_v(t)|^2-N^2)/N\) and the marked disintegration factor \(N^{-f}\), Lean proves the exact scalar identity giving \(C_S G(t)\), including the exponent \(N^{-kf}\). The finite-entry theorem cancels the positive common weight \(G(t)\) in (25)–(27) at each allowed entry and sums (28). It assumes the fixed-entry comparison (25), the class formula (26), and the finite bound (27) in the stated normalization. [Class conversion and varying-entry comparison](NormalizedComparison.lean) · [Liu §13.3, pp. 133–135](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=133)

## Exact open Lean targets

The first local target is `hpush` in `fibre_density_eq_fourier_of_pushforward`. For the actual compact-open marked test at \(T\), construct the continuous density \(g_v\) with the originally normalized vector and value Haar and prove on every sufficiently small cylinder about the nonzero norm value that

\[
\int_{Q_v^{-1}(I_m)} F_{t,v}(y)\,dy_v
=\int_{I_m}g_v(a)\,da_v.
\]

The fibre in this target is \(Q_v(y)=h_v(y,y)\), and \(F_{t,v}\) is a local term of the marked test, after decomposing into finitely many products if necessary. The existing Lean proof of the affine digit count is the local counting input. What remains is to lift the charts to the actual completed local fields with Haar measure, assemble them for the weighted compact test, and identify their measure with the last-vector chart used for \(Q_t\). The latter identification must yield \(m_d(\pi_T)=N^{-f}\). [Exact pushforward premise](FiniteFibreInversion.lean#L113) · [Checked chart-digit count](../RH_LIU_MARKED_FIBRE_EQ26_20261204/MarkedResidueLift.lean#L177) · [Liu’s disintegration](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L8099)

The global target is `hWeil` in `eq26_class_sum_of_rank_one_average`. Instantiate Weil’s one-vector probability-Haar mean for \(U(X_0)\), with target Gram matrix \([\beta]\), the marked finite test \(F_t\), and the original class representatives and gauges. A source audit located Alpöge’s declaration `GlobalTheory.CompanionTheory.SW.siegelWeilUnitaryConvergent` on Lean 4.33.1. The source derives the mean-density identity from a rank induction and Euler-product measure calculation. It accepts a pure finite tensor, which calls for decomposing the actual marked compact-open test into a finite sum of such tensors. The specialization, transitive axiom check, and joined replay with the Liu 4.35.0 work remain open. [Weil §52, Theorem 5](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5988-11511_2006_Article_BF02391774.pdf#page=77) · [Pinned upstream Lean theorem](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/Imports.lean#L9) · [Pinned density proof](https://github.com/CocoSgt/riemann-hypothesis-lean/blob/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4/src/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelDensitiesOfHermitianForm.lean#L92) · [Exact Lean mean premise](NormalizedComparison.lean#L53)

## Nucleus replay

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. All sources compiled with warnings as errors. The independent checker replayed 50 declarations with zero unsafe or partial constants and only `propext`, `Classical.choice`, and `Quot.sound`. The earlier `MarkedClassAverage` and `LiuRealNormFibre` imports have their own replay receipts in their packages.

| Module | Checked declarations | Receipt |
| --- | ---: | --- |
| `SkewFrequencyDuality` | 5 | [PASS](evidence/SkewFrequencyDuality.kernel.json) |
| `FiniteDensityShell` | 20 | [PASS](evidence/FiniteDensityShell.kernel.json) |
| `FiniteFibreInversion` | 5 | [PASS](evidence/FiniteFibreInversion.kernel.json) |
| `NormalizedComparison` | 20 | [PASS](evidence/NormalizedComparison.kernel.json) |
