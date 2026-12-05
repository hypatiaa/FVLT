# The marked finite test and class average for Liu’s equation (26)

This package proves the marked coordinate change, the affine test’s support and invariance, the residue calculation over an arbitrary finite residue field, and the class-averaging normalization. It uses no RH or GRH assumptions. The actual orbital test and the global norm-fibre evaluation remain Lean inputs.

## The test in Liu’s coordinates

At the selected nonzero-discriminant terms, \(t=h(z,\sigma z)\), the projected vector is \(v_0=\operatorname{pr}_{X_0}\sigma z\), and \(\beta=(t\bar t-N^2)/N=h(v_0,v_0)\). The affine marked vector is \(e(t,x)=x-(t/N)z\). In the basis retaining \(z\) and replacing \(x_j\) by \(g=x_j/\bar\pi+z/N\), its two affected coordinates are

\[
(\bar\pi x_j,\ -x_j/\pi-t/N).
\]

The alternate basis with last vector \(z/\pi\) has last coordinate \(-t/\bar\pi\). Lean verifies both transformations using \(N=\pi\bar\pi\), and proves \(h(e(t,x),e(t,x))=-N\) exactly when \(h(x,x)=\beta\) in the orthogonal decomposition. [MarkedCoordinates.lean](MarkedCoordinates.lean) · [Liu §8.1](https://arxiv.org/pdf/2611.38136v1#page=59) · [Liu §10.4](https://arxiv.org/pdf/2611.38136v1#page=80)

The amended test is Liu’s actual formula

\[
F_t(y)=1_{\rm integral\ off\ T}(y)\,
\widetilde{\Psi}_t\bigl(B_{\pi_T}^{-1}(y_T-(t/N)z)\bigr).
\]

For a closed source inclusion, a coordinate homeomorphism, a compact-open off-\(T\) lattice, and a compactly supported locally constant ambient test, Lean proves local constancy, compact support, measurability and the exact support of this pullback. It proves source-level invariance from the linear action fixing \(z\), invariance of the ambient test, and preservation of off-\(T\) integrality. At \(y=(c^\circ)^{-1}v_0\), the off-\(T\) integrality proved in the source makes the evaluation reduce to the ambient test at the displayed affine coordinate. These results take the original \(\widetilde\Psi_t\) and the source embedding as inputs. [MarkedAffineTest.lean](MarkedAffineTest.lean) · [Liu §13.3](https://arxiv.org/pdf/2611.38136v1#page=132)

## Local marked fibres

At the primes \(p_0,p_1,N\) that Liu chooses completely split in \(E\), the conjugate-pair model is split over \(\mathbb Q_p\). At other finite places it is split or unramified quadratic over \(F_{0,v}\). The dyadic places in this family are also split for \(E/F_0\), since \(d\equiv 7\pmod 8\) makes \(-d\) a square in \(\mathbb Q_2\). Conjugation exchanges the two places on \(\mathbb Q(\sqrt{-d})\). The base residue field need not be \(\mathbb F_2\). [Field definitions](https://arxiv.org/pdf/2611.38136v1#page=24) · [Finite local splitting](https://arxiv.org/pdf/2611.38136v1#page=26) · [Completely split primes](https://arxiv.org/pdf/2611.38136v1#page=31)

The normalized chart handles a point whose unscaled norm derivative may have positive valuation. Write \(A(x)=\pi^v a\) for the derivative coefficients at the centre, let \(n=v+s+1\), and set \(y=x+\pi^n u\). Lean proves

\[
Q(y)-Q(x)=\pi^{n+v}P(u),\qquad
P(u)=\sum_i a_i u_i+\pi^{s+1}Q(u).
\]

It also proves that the next digit equation for \(P\), reduced through a residue ring homomorphism with kernel \((\pi)\), is the single affine equation \(\sum_i\bar a_i d_i=\bar b\). One nonzero coefficient makes its solution set have \(1/q_v\) of all digit vectors for any finite residue field of size \(q_v\), with any choice of digit representatives. The counting theorem explicitly takes the norm expansion, the valuation of its linear part, and the current target difference. `coordinateNorm_expansion` proves the expansion for any quadratic coefficient matrix over a commutative ring. [MarkedResidueLift.lean](MarkedResidueLift.lean)

As a written local measure consequence, a chart with one unit normalized coefficient pushes its normalized box Haar to uniform Haar on the corresponding norm-value cylinder. At the first residue depth the affine equation gives equal mass for every value. At every refinement exactly \(1/q_v\) of each parent’s digits land in the prescribed child. Equality on all residue cylinders gives equality of the two measures. The unnormalized contribution of a constant weight \(w\) on a chart over \(U\) is therefore \(w\,\mu_{\rm vec}(\mathrm{box})/\mu_{\rm val}(U)\) at a value in \(U\).

For a nonzero represented local \(\beta_v\), the norm derivative in Liu’s source is surjective over the field, by the trace-one right inverse. Every point of the compact fibre support therefore admits a small chart after clearing lattice denominators and dividing out the derivative valuation. A finite disjoint refinement gives a sum of chart contributions. The compact complement of these charts has norm image missing \(\beta_v\), so it gives zero on a sufficiently small value neighbourhood. This argument explains the local density at a nonunit target without assuming regularity modulo the original lattice’s maximal ideal. The compact covering and Haar disintegration on the actual completions are still written steps. [Liu’s differential and finite Haar normalization](https://arxiv.org/pdf/2611.38136v1#page=134)

## The class factor and the global gap

On a marked class \(\Gamma c K\), the rational transporters into \(cK\) are equivalent to the rational stabilizer of \(cK\). Outside \(\Gamma c K\) they are empty. Lean proves both group statements. Applying the quotient integration formula to the level coset gives class mass equal to level volume divided by stabilizer order. With the trivial stabilizers of Liu Lemma 6.1 and probability Haar, all \(d_C\) class masses are \(1/d_C\). The Lean theorem turns the integral of a class-invariant orbit sum into its unweighted class sum multiplied by \(1/d_C\). Its quotient-integration premise is explicit. [MarkedClassAverage.lean](MarkedClassAverage.lean) · [Liu Lemma 6.1](https://arxiv.org/pdf/2611.38136v1#page=32) · [Liu’s class masses](https://arxiv.org/pdf/2611.38136v1#page=133)

The first missing construction is the compact step extension \(\widetilde\Psi_t\) from the actual \(G_t(p,q)\) and orbital tensors \(V_p(l)\), with the original \(H\cap J\) invariance and lattice. The source forms it from

\[
V_p(l)=D_\varrho^T(p,1)\int W_Z(y)\otimes W_Z(lw_p^{-1}y)^*\,d\mu(y)
\]

and an \(H\)-average of its mixed Gram pairings. Constructing this same test in Lean is what allows the checked pullback and local charts to apply to Liu’s \(F_t\). The remaining global equality is Weil’s one-vector Siegel formula **on that test**, with the prescribed additive fibre gauge and Haar normalizations. Only that equality identifies the class sum with \(d_C|D_E|^{1/4}\) times the real-place factors and \(D_f(F_t,\beta)\). [Liu’s orbital tensor and quotient integral](https://arxiv.org/pdf/2611.38136v1#page=80) · [Liu’s finite step extension](https://arxiv.org/pdf/2611.38136v1#page=132) · [Equation (26)](https://arxiv.org/pdf/2611.38136v1#page=133)

## Nucleus replay

All four modules built from source with warnings treated as errors on Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. A separate kernel replay checked 72 declarations, including generated declarations. It found zero unsafe or partial declarations and only `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Replayed declarations | Kernel receipt |
| --- | ---: | --- |
| Marked coordinates | 10 | [PASS](evidence/MarkedCoordinates.kernel.json) |
| Affine finite test | 13 | [PASS](evidence/MarkedAffineTest.kernel.json) |
| Translated residue lift | 27 | [PASS](evidence/MarkedResidueLift.kernel.json) |
| Class average | 22 | [PASS](evidence/MarkedClassAverage.kernel.json) |

The Lean signatures use local algebra, topology, and measure-theoretic hypotheses. The quotient-integration formula is an explicit premise, and the actual local density and global identity in equation (26) remain to be instantiated. [Source and receipt hashes](SHA256SUMS.txt)
