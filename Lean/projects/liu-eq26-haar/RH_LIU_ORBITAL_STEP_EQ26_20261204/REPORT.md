# Liu’s last-vector orbital test for equation (26)

Lean now constructs a compact, nonnegative, locally constant ambient extension from the averaged last-vector test. The construction preserves the action of the compact level group. The concrete semilocal matrix calculations remain to be supplied to this construction. All proofs here are independent of RH and GRH.

## What Lean verifies

1. `orbitalTensor` uses Liu’s translated integral with density multiplier, with the conjugate tensor pairing supplied as an operation. A left Haar change of variable gives right level invariance when the conjugate \(w_pkw_p^{-1}\) fixes \(W_Z\) on the left. The checked commuting case reduces this to left invariance under \(k\) itself. A common compact support for simultaneous nonzero test values implies integrability, local constancy in \(l\), and compact support of \(V_p(l)\). [OrbitalTensor.lean](OrbitalTensor.lean) · [Liu §10.4](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4547)
2. For the real mixed Gram integrand \(B_t(l)\), the stabilizer average is \(\int_H B_t(hl)\,dh\). Changing lifts translates the right Haar variable. For \(l\) in a compact neighborhood \(L\), the potentially nonzero \(h\) lie in \(H\cap (\operatorname{tsupp}B_t)L^{-1}\), which is compact since \(H\) is closed. The average is locally constant, and its support on the orbit lies in the image of \(\operatorname{tsupp}B_t\). Lean proves descent to the quadric given the orbit map and its continuous local sections. It also proves integrability under the finite-on-compacts Haar hypothesis. [OrbitalQuadric.lean](OrbitalQuadric.lean) · [Liu’s last-vector orbit](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4575)
3. Lean constructs the extension by covering the compact support with compact-open patches. Saturating each patch under the compact level group keeps it compact and open, and preserves its assigned value on the quadric. Gluing finitely many patches and setting the function to zero elsewhere yields a nonnegative, invariant extension. The assembled theorem agrees on every lift with the orbital integral and can supply the ambient test to the earlier affine pullback. [OrbitalStepExtension.lean](OrbitalStepExtension.lean) · [Assembled theorem](OrbitalQuadric.lean#L124) · [Liu §13.2](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L7924)

## First remaining concrete calculation

For a fixed head \(p\), exhibit one compact set \(C_p\subset G_T\times G_T\) such that

\[
W_Z(y)\ne 0,\qquad W_Z(lw_p^{-1}y)\ne 0
\quad\Longrightarrow\quad (l,y)\in C_p.
\]

This is the explicit premise `hC` of `orbitalTensor_step`. The source proves it by writing the two active points as unipotent moves into the integral compact and bounding all remaining blocks. In the lower-left block \(M=E_1D_pA_2\), with \(D_p=\operatorname{diag}(p_i)\), Lean verifies that the first pivot is \(p_0\). Dividing the first column and row by that pivot recovers the corresponding unitriangular entries. The Schur step \(M_{ij}-M_{i0}M_{0j}/p_0\) has the same block formula with the first head removed. Lean iterates this to obtain continuous recovery maps for both factors on the entire matrix space at a fixed nonzero head. In particular, a compact input family gives common compact sets containing the two factors. The next concrete block calculation is to recover the blocks incident to the middle space from the lower-middle and middle-left equations, using the known factors and \(D_p^{-1}\). The middle-middle and corner blocks, inverse control, and joint support for \((l,y)\) remain open. [First pivot](OrbitalFirstPivot.lean#L16) · [Compactness of the recovered factors](OrbitalTriangularRecovery.lean#L105) · [Block elimination in Liu §10.4](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4556)

Two concrete inputs also remain. The right level calculation must be instantiated with Liu’s \(W_Z\), \(w_p\), and \(H\cap J\). The local sections must be instantiated with his two-reflection construction, including the square root near one at dyadic places. The assembly takes compactness, nonnegativity, and right level invariance of the real mixed Gram integrand as explicit hypotheses. The actual real factors, local Haar density, and normalized Weil equality in equation (26) remain open in Lean. [Liu’s local section](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L4579) · [Equation (26)](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L8024)

## Nucleus replay

All five modules compiled from source with warnings treated as errors, on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The separate kernel audit checked **45 declarations**, including generated declarations. It found zero unsafe or partial declarations and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Replayed declarations | Receipt |
| --- | ---: | --- |
| OrbitalStepExtension | 17 | [PASS](evidence/OrbitalStepExtension.kernel.json) |
| OrbitalTensor | 11 | [PASS](evidence/OrbitalTensor.kernel.json) |
| OrbitalQuadric | 5 | [PASS](evidence/OrbitalQuadric.kernel.json) |
| OrbitalFirstPivot | 3 | [PASS](evidence/OrbitalFirstPivot.kernel.json) |
| OrbitalTriangularRecovery | 9 | [PASS](evidence/OrbitalTriangularRecovery.kernel.json) |

[Source and receipt hashes](SHA256SUMS.txt)
