# Liu §11.3 — Real terminal orbital vectors

Nucleus kernel replay passed for all six modules and 204 declarations. The new proofs use only `propext`, `Classical.choice`, and `Quot.sound`. They use neither RH nor GRH as a hypothesis or as a proof dependency.

## The terminal vectors and their transport

For the marked negative unit vector `z` with positive orthogonal complement, the last entry is \(c=h(z,\sigma z)\). Lean proves \(|c|\ge1\) and constructs the unitary \(a(c)\) on the marked positive and negative plane. In that ordered basis the matrix is

\[
a(c)=\begin{pmatrix}\overline c&\sqrt{|c|^2-1}\\-\sqrt{|c|^2-1}&-c\end{pmatrix}.
\]

It is the identity on the orthogonal complement of the plane. Lean proves that the last entry is \(c\) and factors \(\sigma=h_1a(c)h_2\) with both compact factors fixing `z`. The construction is on the attainable region \(|c|\ge1\). The paper's auxiliary convention \(a(c/|c|)\) for subunit \(c\ne0\) is outside that region. [Liu §11.3, pp. 96–97](../LIU_2611_38136_SOURCE_20261201/2611.38136v1.pdf#page=96) · [Representative and factorization](RealTerminalRepresentative.lean#L320)

The vector uses the original inverse argument, Haar integral, and weight

\[
T_p(\sigma)=\int_G F(y)\otimes F((w_p\sigma)^{-1}y)^*\,dg(y),\qquad
\Xi_p(\sigma)=A_pT_p(\sigma),\qquad
A_p=\frac{\sqrt{c_G}}{d_I}(|c|^2-1)_+^{(k-1)/2}\prod_{i<r}|p_i|^{k+1+2(r-i-1)}.
\]

`RealCutBessel.lean` defines \(F=\chi\sqrt{d_I}A/\|A\|_2\) from the graph integral \(A\), the original cutoff, and the quotient norm. Right invariance of graph Haar gives left equivariance; the cutoff preserves it. Left translation by \(h_1\) in the terminal Haar integral then proves

\[
\Xi_p(\sigma)=\bigl(U_{h_1}\otimes\overline{U_{h_2^{-1}}}\bigr)\Xi_p(a(c))\qquad\text{for every head }p.
\]

Commutation with each \(w_p\) follows from its Witt head block and the compact factor's middle block. The same compact factors are chosen before quantifying over the heads. `graphTerminal_common_entry` composes two such transports through \(a(c)\) to give one unitary carrying every head from \(\sigma\) to \(\tau\) when their last entries agree. `headCoordinates_boundary` proves the scaled vectors vanish at \(|c|=1\) when \(k>1\). [Graph cut and equivariance](RealCutBessel.lean#L101) · [Haar transport and the scale](RealTerminalTensor.lean#L89) · [Same-entry theorem](RealTerminalFromEntry.lean#L90)

This supplies the real-place unitary input of `markedMixedGram_common_real_unitary`. At each real place it preserves every inner product between two heads, and hence preserves the mixed Gram integrand at fixed last entry. The support proof uses both nonzero factors of the orbital integrand to bound the Haar variable in one compact set, uniformly over a compact set of unit heads. The joined integrability theorem gets the required move into the norm box from the original scalar cutoff. [Mixed Gram invariance](../RH_LIU_GLUED_GRAM_EQ26_20261204/MarkedMixedGramLevel.lean#L57) · [Compact support](RealTerminalSupport.lean#L138) · [Integrability of the graph-cut tensor](RealTerminalIntegrability.lean#L37)

## Scope and remaining work

The terminal theorem takes the marked real group, its graph and Haar data, the discrete-series coefficient and quotient measure, and the compatible floor and Witt-block realizations as inputs. The support result also takes continuity of the marked cut and the identification of its size with the original norm box. The proof derives the common factorization, head commutation, cut covariance, and unitary action from those inputs. Constructing and verifying the original place-by-place discrete-series data, including the nonzero quotient norm and the quantitative stationary estimate of §12.4, remains separate. For the subsequent equation (26) path, the fixed-entry Gram invariance is available; the normalized comparison over varying entries and the local density still need their own proofs.

## Nucleus replay

Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Each module compiled with warnings treated as errors. `IndependentFVLTReplay436.lean` checked each emitted module, with zero unsafe or partial constants. The SHA-256 manifest pins the local copies of the source and receipts.

| Module | Declarations | Kernel receipt |
| --- | ---: | --- |
| `RealCutBessel` | 21 | [PASS](evidence/RealCutBessel.kernel.json) |
| `RealTerminalRepresentative` | 85 | [PASS](evidence/RealTerminalRepresentative.kernel.json) |
| `RealTerminalSupport` | 20 | [PASS](evidence/RealTerminalSupport.kernel.json) |
| `RealTerminalTensor` | 39 | [PASS](evidence/RealTerminalTensor.kernel.json) |
| `RealTerminalFromEntry` | 34 | [PASS](evidence/RealTerminalFromEntry.kernel.json) |
| `RealTerminalIntegrability` | 5 | [PASS](evidence/RealTerminalIntegrability.kernel.json) |
