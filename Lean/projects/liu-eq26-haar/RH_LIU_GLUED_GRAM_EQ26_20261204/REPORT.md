# Liu’s glued local factors and mixed Gram integrand

Lean identifies the marked integral model over the semilocal product ring with its local factors. It constructs Liu’s common-entry mixed Gram sum from the finite Bessel tensor and the scaled real-place vectors, and derives its left and right \(H\cap J\) invariance. The proofs use no RH or GRH assumptions.

## The marked lattice and its local factors

The marked change of basis retains \(z\) and replaces the distinguished source vector by \(x_k/\bar\pi+z/N\), with \(N=\pi\bar\pi\). Lean verifies the two-way chart, its Gram block \(\left(\begin{smallmatrix}0&-1\\-1&-N\end{smallmatrix}\right)\), and the source intersection with \(z=0\). That intersection imposes precisely that the distinguished source coordinate lie in \(\pi O\), with the unchanged coordinates in \(O\). Applying the chart over the semilocal ring agrees with applying it separately at every conjugation orbit. One split pair is a single factor with the exchange involution. [Glued chart](GluedLocalFactors.lean#L31) · [Integral product](GluedLocalFactors.lean#L196) · [Liu’s glued lattice calculation](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L7893)

The unitary matrix model factors topologically as well. A matrix and its inverse are integral exactly when their local components are. Fixing the marked vectors, preserving the Gram form, and satisfying the principal congruence are all componentwise. The principal ideals live in the local **integer subrings**, so the condition remains meaningful when the ambient scalar factors are fields. The inverse orbit map carries \(u^{-1}z\) to the tuple \((u_v^{-1}z_v)_v\). The code takes the supplied local completions, involutions, and integral rings as the factors of Liu’s semilocal ring. [Marked matrix factorization](SemilocalUnitaryFactors.lean#L196) · [Inverse orbit map](SemilocalUnitaryFactors.lean#L108) · [Liu’s finite field data](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4420)

## The exact finite level action

The unipotent character extends to \(UJ\) by \(\chi(uj)=\psi(u)\) and is zero off \(UJ\). Lean proves that this value is independent of the factorization using the triviality of \(\psi\) on \(U\cap J\). It proves the relevant glued-lattice congruence as well. The columns \(e_j\) and \(z\) survive the glued basis change, and each coordinate functional along the earlier isotropic vectors reads an unchanged coefficient. The consecutive root entries and the last root entry therefore lie in the principal ideal when the matrix is at principal level. The phase argument \(-\sigma/(M\delta_E)\) then lies in the inverse different: the proof explicitly cancels the \(M\) for \(\sigma=Ma\). The triviality of the additive character on the inverse different is the conductor input. [Bessel character extension](BesselCharacterLevel.lean) · [Glued level and conductor](GluedRootConductor.lean#L133) · [Liu’s conductor normalization](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L3441)

Write a stabilizer element as \(\operatorname{diag}(1,L,1)\), with \(Lz=z\). Conjugating a unipotent with upper blocks \((A,B,C,D,E)\) fixes \(A,C,E\), sends \(B\) to \(BL^{-1}\), and sends \(D\) to \(LD\). In particular the consecutive simple-root coefficients in \(A\) are fixed, and \(BL^{-1}z=Bz\) fixes the last root. This proves normalization and character preservation for the identified upper unipotent subgroup. For \(k\in H\cap J\), moving \(k\) past the unipotent factor of \(UJ\) and into the right \(J\)-factor proves \(W_Z(ky)=W_Z(y)\), including at points where the test vanishes. The proper-head Weyl matrix commutes with the same middle block. A left Haar change of variable then proves \(V_p(lk)=V_p(l)\); the same test also gives \(V_p(kl)=V_p(l)\). Neither invariance is an input to the checked mixed Gram theorem. [Witt conjugation](WittLevelConjugation.lean#L79) · [Finite tensor invariance](BesselTensorLevel.lean) · [Liu §13.2](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L7911)

## The common-entry integrand

The Lean expression uses the finite integral \(V_p(l)\) with the head density \(D^T_\varrho(p,1)\), the genuine residue-pair coordinates of \(W_Z(y)\otimes W_Z(lw_p^{-1}y)^*\), and the product of the marked real-place pairings. If \(a_p\) is the tensor of the scaled real-place head vectors, Lean proves the equality

\[
H_t(l)=\sum_{p,q}\langle a_p,a_q\rangle\langle V_p(l),V_q(l)\rangle
      =\sum_{\alpha_1,\alpha_2}\left\|\sum_p V_p(l)_{\alpha_1,\alpha_2}a_p\right\|^2.
\]

This verifies that the complex expansion is real and nonnegative. The compact support recovery for each fixed head gives a compactly supported locally constant \(H_t\) on the last-floor group. The two level symmetries of \(V_p\) prove both symmetries of \(H_t\). The real-place transport lemma separately shows that a common unitary on every head at a place leaves the integrand unchanged. [Mixed Gram and real-place product](MixedGramIntegrand.lean) · [Assembled formula and level invariance](MarkedMixedGramLevel.lean#L84) · [Compact-step conclusion](MarkedMixedGramLevel.lean#L123) · [Liu’s common-entry definition](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L7840)

## Remaining input to equation (26)

The construction takes the coordinates of Liu’s original real terminal orbital vectors as input. The proof that changing the representative at a common last entry gives the same head-independent unitary transport for those vectors still needs the concrete real orbital construction of §11.3. The glue, finite support, quotient-map, and mixed Gram modules identify the data and the conclusion required at the interface. To finish equation (26) one must also verify the local density identification and apply the normalized one-vector Weil identity to the resulting adelic test. [Prior inverse-orbit sections](../RH_LIU_ORBITAL_SECTION_EQ26_20261204/REPORT.md) · [Equation (26)](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L8024)

## Nucleus replay

All eight modules compiled with warnings treated as errors on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The separate kernel replay checked **204 declarations**, including generated declarations, with zero unsafe or partial declarations. Its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Replayed declarations | Receipt |
| --- | ---: | --- |
| GluedLocalFactors | 47 | [PASS](evidence/GluedLocalFactors.kernel.json) |
| SemilocalUnitaryFactors | 52 | [PASS](evidence/SemilocalUnitaryFactors.kernel.json) |
| BesselCharacterLevel | 21 | [PASS](evidence/BesselCharacterLevel.kernel.json) |
| WittLevelConjugation | 18 | [PASS](evidence/WittLevelConjugation.kernel.json) |
| MixedGramIntegrand | 26 | [PASS](evidence/MixedGramIntegrand.kernel.json) |
| BesselTensorLevel | 5 | [PASS](evidence/BesselTensorLevel.kernel.json) |
| MarkedMixedGramLevel | 11 | [PASS](evidence/MarkedMixedGramLevel.kernel.json) |
| GluedRootConductor | 24 | [PASS](evidence/GluedRootConductor.kernel.json) |

[Source and receipt hashes](SHA256SUMS.txt)
