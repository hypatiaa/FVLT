# Continuous sections of Liu’s last-vector orbit map

Lean proves a continuous local section of \(l\mapsto l^{-1}z\) at a lifted vector of nonzero unit norm. It also proves that this map is onto and a quotient map for a characteristic-zero field factor and for a split pair. The finite-product and matrix-topology lemmas supply the assembly for the semilocal model. No RH or GRH enters the proofs. [Liu §10.4](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4575)

## The source’s near-one branch and two reflections

Write \(a=l_0^{-1}z\), \(b=h(a,e)\), and \(d=\bar b/b\). On a complete ultrametric field of characteristic zero, Lean constructs the unique small solution of

\[
u+u^2=(d-1)/4,\qquad \lambda(d)=1+2u.
\]

The construction is a contraction on the closed ball of radius \(\|(d-1)/4\|<1\). Lean proves \(\lambda(d)^2=d\), continuity, \(\|\lambda(d)-1\|<\|2\|\), and inversion compatibility. The isometric-involution case gives \(\lambda\bar\lambda=1\) and \(\lambda b=\bar\lambda\bar b\). The split-pair theorem proves the same identities with the involution that swaps the two components. The square-root and continuity declarations were instantiated over \(\mathbb Q_2\) in a Nucleus smoke check. [NearOneRoot.lean](NearOneRoot.lean)

Given that alignment and unit self-pairings for the reflection vectors, Lean verifies the exact algebra in Liu’s section. Multiplication by \(\lambda\) preserves the form. Reflection in \(a+\lambda e\) sends \(\lambda e\) to \(-a\). Reflection in \(a\) sends \(-a\) to \(a\). Composing with \(l_0\) gives a lift whose inverse sends \(z\) to \(e\). [HermitianReflections.lean](HermitianReflections.lean)

## The rational section and its topology

For \(v=a+e\) and \(c=h(v,e)\), the equal-norm condition gives \(h(v,v)=c+\bar c\). When \(c\) is a unit, Lean checks that

\[
T_{v,c}(x)=x-c^{-1}h(v,x)v
\]

preserves the Hermitian form. Its inverse uses \(\overline{c^{-1}}\), and \(T_{v,c}(e)=-a\). The reflection in \(a\) completes the section. At \(e=a\), the denominator is \(2h(a,a)\), a unit in the local field even at residue characteristic two. Over a ring with open units, the formula therefore gives a continuous neighborhood section. Both the forward isometry and its inverse are continuous in the chart parameter. This rational construction also gives the continuity step without invoking the near-one branch. [RankOneUnitary.lean](RankOneUnitary.lean) · [ContinuousOrbitSection.lean](ContinuousOrbitSection.lean)

Over one field, use the phases \(1\) and \(-1\). The two resulting denominators sum to \(2h(a,a)\), so one is nonzero. For the split ring \(F\times F\) with conjugation exchanging the factors, the phase \((t,t^{-1})\) has norm one. Each denominator component rules out at most one nonzero value of \(t\), so a common choice exists. These arguments produce lifts on the whole nonzero quadric. Lean also proves that the pointwise topology on forward and inverse isometries is induced by their finite matrix entries, and that local sections combine across finite products to give a quotient map on the product. [SplitOrbitSection.lean](SplitOrbitSection.lean) · [OrbitSectionMatrixTopology.lean](OrbitSectionMatrixTopology.lean) · [FiniteProductOrbitSection.lean](FiniteProductOrbitSection.lean)

## What remains for equation (26)

The factor theorems use the unit norm, continuous form, and the local field or split-pair structures. The remaining semilocal wiring is to identify Liu’s specific \(G_\varrho\) and quadric in the glued lattice with the product of these matrix models. The orbit descent can then take the quotient-map theorem as a proof. It still needs the actual finite mixed Gram integrand assembled from \(V_p\) and the real head Gram factors, with the original \(H\cap J\) invariance. Finally the local Haar density and the normalized one-vector Weil identity must be established on that exact test. Equation (26) remains open in Lean. [Previous orbit extension](../RH_LIU_ORBITAL_STEP_EQ26_20261204/OrbitalQuadric.lean#L124) · [Equation (26)](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L8024)

## Nucleus replay

All seven modules compiled with warnings treated as errors on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The separate kernel replay checked **105 declarations**, including generated declarations, with zero unsafe or partial declarations. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Replayed declarations | Receipt |
| --- | ---: | --- |
| NearOneRoot | 31 | [PASS](evidence/NearOneRoot.kernel.json) |
| HermitianReflections | 23 | [PASS](evidence/HermitianReflections.kernel.json) |
| RankOneUnitary | 25 | [PASS](evidence/RankOneUnitary.kernel.json) |
| ContinuousOrbitSection | 16 | [PASS](evidence/ContinuousOrbitSection.kernel.json) |
| SplitOrbitSection | 3 | [PASS](evidence/SplitOrbitSection.kernel.json) |
| OrbitSectionMatrixTopology | 5 | [PASS](evidence/OrbitSectionMatrixTopology.kernel.json) |
| FiniteProductOrbitSection | 2 | [PASS](evidence/FiniteProductOrbitSection.kernel.json) |

[Source and receipt hashes](SHA256SUMS.txt)
