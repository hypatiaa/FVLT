# Joint compact support for Liu’s last-floor Bessel tensor

For a fixed head with every coordinate a unit, Lean derives compact support in the two variables \((l,y)\) from the compact integral level and the Witt block identities. It uses that result to prove that \(V_p(l)\) is integrable in its defining variable \(y\), locally constant in \(l\), and compactly supported on the closed last-floor subgroup. The construction works over a commutative topological ring with continuous involution, which allows the semilocal product and an involution that exchanges split factors. There are no RH or GRH assumptions.

## Where the support comes from

In Liu’s finite coordinate basis,

\[
W_Z(g)_c=\chi(gc^{-1}),\qquad \operatorname{supp}\chi\subset UJ.
\]

One nonzero coordinate writes \(g=u(jc)\) with \(jc\in K_T\). Applied to the two arguments of the orbital integrand, this gives \(y=u_1^{-1}k_1\) and \(lw_p^{-1}y=u_2k_2\). Therefore

\[
M=k_1 k_2^{-1}=u_1w_p l^{-1}u_2.
\]

Lean proves the exact two-factor support implication and the group identity from the defining support of \(\chi\). [OrbitalActiveTest.lean](OrbitalActiveTest.lean) · [Liu §10.3](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4428) · [Liu §10.4](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4548)

In the order \((e,W,e^*)\), the two unipotents have blocks

\[
u_i=\begin{pmatrix} A_i&B_i&C_i\\0&I&D_i\\0&0&E_i\end{pmatrix}.
\]

Write \(P=\operatorname{diag}(p_j)\), \(S=l^{-1}|_W\), and \(J_0\) for the middle Gram matrix. The six block identities checked in Lean are

\[
\begin{aligned}
M_{31}&=E_1 P A_2, & M_{32}&=E_1 P B_2,\\
M_{21}&=D_1 P A_2, & M_{22}&=S+D_1 P B_2,\\
M_{11}&=C_1 P A_2, & M_{33}&=E_1 P C_2.
\end{aligned}
\]

The lower-left block recovers \(E_1\) and \(A_2\) using unit pivots, with no field division on the ambient ring. Their determinants are one, so their inverses are adjugates. The middle equations and the top-left equation recover \(D_1,B_2,S,C_1\). The Gram equations give \(A_1=(E_1^*)^{-1}\) and \(B_1=-A_1D_1^*J_0\). This determines enough blocks to recover \(l\) and \(y\). Specifically, recover \(l\) from \(S^{-1}=J_0^{-1}S^*J_0\) and \(y\) from the full Gram adjoint of \(u_1\) applied to \(k_1\). [Block identities](OrbitalBlockModel.lean) · [Unit triangular recovery](UnitTriangularRecovery.lean) · [Continuous recovery of the output pair](OrbitalJointSupport.lean)

For fixed \(p\), the recovery map is continuous on all input matrix pairs. Its image on \(K_T\times K_T\) is compact and contains every pair with both Bessel arguments nonzero. Pulling this compact set back through a closed matrix realization gives the joint support in the group. The theorem takes the compactness of \(K_T\), the closed Gram-preserving matrix realization, and the unipotent, Weyl, and last-floor block shapes as explicit structural inputs. It constructs the support bound without taking it as a premise. [Group support theorem](OrbitalBesselCompact.lean)

The right \(J\)-invariance of \(\chi\) transfers to \(W_Z\) because the chosen representatives normalize \(J\). With \(J\) open, \(W_Z\) is locally constant. Joint compact support and finite-on-compacts Haar then give integrability and the compact-step result for the tensor on the last-floor subgroup. The recovery of triangular factors is jointly continuous in the unit head and input matrix. The assembled tensor result here is for a fixed head. [Integrated Bessel tensor theorem](OrbitalBesselTensor.lean)

## Remaining concrete instantiations for equation (26)

The current Lean modules describe the semilocal model by its matrix and level data. Liu’s chosen \(A_T\), \(K_T\), and original level packet still need to be instantiated in that interface. The next orbital step is to build the actual mixed Gram integrand from the finite \(V_p\) and real head Gram factors, and to prove the continuous local sections of \(l\mapsto l^{-1}z\) on the quadric. Liu uses two reflections and the square root near one obtained by solving \(u^2+u=(d_0-1)/4\), including residue characteristic two. Those sections feed the already-checked orbit descent and invariant extension. The local Haar density and the normalized Weil equality in equation (26) also remain open in Lean. [Liu’s local sections](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4575) · [Previous orbit descent](../RH_LIU_ORBITAL_STEP_EQ26_20261204/OrbitalQuadric.lean#L124) · [Equation (26)](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L8024)

## Nucleus replay

All six modules compiled with warnings treated as errors on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The separate replay checked **99 declarations**, including generated declarations, with zero unsafe or partial declarations. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Replayed declarations | Receipt |
| --- | ---: | --- |
| UnitTriangularRecovery | 5 | [PASS](evidence/UnitTriangularRecovery.kernel.json) |
| OrbitalBlockModel | 32 | [PASS](evidence/OrbitalBlockModel.kernel.json) |
| OrbitalActiveTest | 11 | [PASS](evidence/OrbitalActiveTest.kernel.json) |
| OrbitalJointSupport | 37 | [PASS](evidence/OrbitalJointSupport.kernel.json) |
| OrbitalBesselCompact | 2 | [PASS](evidence/OrbitalBesselCompact.kernel.json) |
| OrbitalBesselTensor | 12 | [PASS](evidence/OrbitalBesselTensor.kernel.json) |

[Source and receipt hashes](SHA256SUMS.txt)
