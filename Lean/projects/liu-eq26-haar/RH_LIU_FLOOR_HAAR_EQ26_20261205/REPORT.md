# Liu’s floor Haar and terminal norm-fibre gauge

The quotient step is now proved for the floor Haar constructed from the stabilizer and orbit slice. Lean builds that floor measure, checks right invariance and section independence, and recovers the orbit measure by restricting to the tube over the mass-one stabilizer subgroup. It also constructs the split norm-fibre measures and proves their terminal comparison on a pivot chart. The proofs use no RH or GRH assumptions.

## The group quotient

At the top Liu uses the inverse orbit map \(g\mapsto g^{-1}z\) with stabilizer \(H=G_n\). Choose the orbit lift \(\sigma(e)\). Lean proves the exact left-coset criterion for the inverse orbit map. It also patches the earlier continuous rational sections of the marked split Hermitian quadric to a Borel section, using a countable open subcover and the first chart on that cover. [Inverse-orbit coset criterion](MeasurableOrbitGauge.lean#L52) · [Marked split Borel section](MarkedSplitOrbitGauge.lean#L17)

In the coordinates \(\Phi(h,e)=h\sigma(e)\), define the floor measure as \(\Phi_*(\rho\otimes\nu)\). Translating by \(g\) sends \((h,e)\) to \((h c(e,g),e\cdot g)\). Lean derives the cocycle from the section and proves invariance of the resulting floor measure from invariance of the orbit measure. Changing the section is the same stabilizer-coordinate change with trivial action on the orbit. The construction therefore gives the same floor measure for every section. [Floor convolution and section independence](OrbitFloorHaar.lean)

For a symmetric positive compact stabilizer cell \(A\), Lean constructs the right Haar by inverting the Haar normalized on \(A\). This gives \(\rho(A)=1\). On the tube \(\Phi(A\times Y)\), pushing forward the restriction of the constructed floor measure by the orbit map recovers \(\nu\) exactly. This is a measure equality. The proof also shows that two orbit measures inducing the same floor measure under the same stabilizer normalization must agree. [Compact stabilizer normalization and quotient recovery](NormalizedStabilizerHaar.lean#L39) · [Liu §10.2, pp. 76–77](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=77)

## The additive norm gauge

The trace-one splitting \(c=\tau\operatorname{Tr}(c)+(c-\tau\operatorname{Tr}(c))\) takes the integer lattice to the product of the integer norm line and the integer skew line. With the original mass-one integer boxes it has unit Haar Jacobian. In the split algebra this is the additive shear \((x,y)\mapsto(x+y,y)\). Lean derives the split pivot cancellation when scaling by \((t_1,t_2)\) contributes the same modulus as the induced trace coefficient \(t_1t_2\). This uses no division by two. [Trace split and pivot cancellation](TraceSplitHaar.lean)

Lean now constructs the gauge as the pushforward of the parameter Haar weighted by the inverse pivot modulus, proves its support is on the designated norm fibre, and proves its disintegration against the original additive norm-value Haar. In the split norm chart a terminal coordinate changes the residual norm value, and the measure on the other solved coordinates stays exactly the same. [Constructed split fibre gauge](SplitNormGauge.lean#L55)

To address Liu’s invariance argument, the package proves the full determinant formula for product additive Haar over a locally compact normed field, by diagonal scalings and transvections. In the actual split vector–covector action, the inverse-transpose factor has the inverse determinant modulus. Thus the action preserves ambient Haar and the norm. Lean transports every weighted norm-cylinder integral under that action and proves equality of two continuous fibre densities at a prescribed value from shrinking cylinders. [Local matrix Haar](LocalMatrixHaar.lean#L48) · [Split unitary cylinder transport](SplitUnitaryHaar.lean#L83) · [Pointwise equality of continuous densities](FibreGaugeInvariance.lean#L45)

The terminal chart now uses the gauge as a measure rather than a density expression alone. With the checked product-Haar change \(w=-\bar\pi^{-1}t\), Lean proves the iterated-integral identity for the constructed gauge with Jacobian \(\operatorname{md}_T(\pi)^{-1}\). The source fibre is evaluated at the norm shifted by the last coordinate. Together with the previously computed \(\operatorname{md}_T(\pi)=N^{-f}\), this gives the factor in the reverse comparison on that chart. [Terminal chart disintegration](TerminalGaugeDisintegration.lean#L20) · [Previously checked modulus](../RH_LIU_WEIGHTED_HAAR_EQ26_20261204/TerminalModulus.lean#L132)

## Exact remaining identification

For the original glued lattice over \(T\), let \(\nu_{\rm mark}\) be the measure on the top quadric obtained by patching the normalized pivot gauges. The remaining assembly lemma must construct this one measure in the actual semilocal coordinates and identify the right action on the marked orbit with the split action on its local charts. In particular it must prove

\[
(e\mapsto g^{-1}e)_*\nu_{\rm mark}=\nu_{\rm mark}
\quad(g\in G_\varrho),
\]

using the measured overlap and full-measure chart statements for the actual glued norm. This supplies `hν` in `floorMeasure_right_invariant`. It also needs to identify the compact subgroup \(K_T\cap G_n\) in those same coordinates and match the top factor of Liu’s floor convolution with `floorMeasure`. The replayed construction, stabilizer normalization, and chart disintegration then apply without assuming the desired terminal measure equality. In particular the package has not yet produced the single semilocal measure identity \((\mathrm{pr}_{X_0})_*dQ_{\varrho,t}=\operatorname{md}_T(\pi)^{-1}d\nu_{t\bar t/N-N,T}\) for Liu’s full marked floor. The global Weil average in equation (26) is a later step. [Exact invariance input](OrbitFloorHaar.lean#L108) · [Liu’s full-measure pivot lemma, p. 75](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=75)

## Nucleus replay

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Sources compiled with warnings as errors. The independent checker accepted all **119 declarations** in ten modules, with zero unsafe or partial declarations. The axiom sets are subsets of `propext`, `Classical.choice`, and `Quot.sound`. The SHA-256 manifest pins the sources and receipts.

| Module | Declarations | Receipt |
| --- | ---: | --- |
| `OrbitFloorHaar` | 49 | [PASS](evidence/OrbitFloorHaar.kernel.json) |
| `MeasurableOrbitGauge` | 4 | [PASS](evidence/MeasurableOrbitGauge.kernel.json) |
| `NormalizedStabilizerHaar` | 5 | [PASS](evidence/NormalizedStabilizerHaar.kernel.json) |
| `MarkedSplitOrbitGauge` | 2 | [PASS](evidence/MarkedSplitOrbitGauge.kernel.json) |
| `TraceSplitHaar` | 29 | [PASS](evidence/TraceSplitHaar.kernel.json) |
| `LocalMatrixHaar` | 6 | [PASS](evidence/LocalMatrixHaar.kernel.json) |
| `FibreGaugeInvariance` | 2 | [PASS](evidence/FibreGaugeInvariance.kernel.json) |
| `SplitUnitaryHaar` | 9 | [PASS](evidence/SplitUnitaryHaar.kernel.json) |
| `SplitNormGauge` | 12 | [PASS](evidence/SplitNormGauge.kernel.json) |
| `TerminalGaugeDisintegration` | 1 | [PASS](evidence/TerminalGaugeDisintegration.kernel.json) |
