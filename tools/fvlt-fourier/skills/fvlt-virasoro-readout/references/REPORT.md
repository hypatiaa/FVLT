# The ambient Virasoro action on completed FVLT Fock space

The charge-one action extends to a common dense invariant domain containing infinite superpositions. Each individual mode has a closed extension and the two opposite modes are Hilbert adjoints. The commutator already holds on the common domain of all ordered products. This extension uses the ambient polynomial modes in FVLT II.21 and the standard oscillator inner product. [FVLT polynomial Lean theorem](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/virasoro-polynomial/VirasoroPolynomial.lean#L15)

## 1. Give the polynomial core its Fock norm

Complexify the rational polynomial core by extending its mode formulas complex-linearly. Declare distinct monomials orthogonal and set
\[
  \|X^\alpha\|^2=\alpha_0!\prod_{j\ge1}j^{\alpha_j}\alpha_j!,
  \qquad E(\alpha)=\sum_{j\ge1}j\alpha_j.
\]
Both expressions are finite since an occupation \(\alpha\) has finite support. With \(X_0\) included this is the usual positive-label Fock space tensored with a spectator Hilbert factor, and the choice \(\|X_0^a\|^2=a!\) fixes its normalization. It allows the extension to retain every polynomial in the existing Lean model. The zero oscillator is zero.

For \(j>0\), the weight of \(\alpha+e_j\) is \(j(\alpha_j+1)\) times that of \(\alpha\). Consequently multiplication by \(X_j\) and \(j\partial_j\) are adjoint on monomials, then on polynomials by sesquilinearity. Each quadratic term in \(L_m\) shifts energy by \(-m\), and its adjoint is the corresponding term of \(L_{-m}\). For a pair of polynomial tests take a common oscillator cutoff past their largest labels. The finite sums are adjoint at that cutoff. The stabilization theorem identifies both with the polynomial modes. The \(m=0\) formula is \(\sum_{j\ge1} j X_j \partial_j\), so \(L_0 X^\alpha=E(\alpha)X^\alpha\).

Let \(H_E\) be the completed energy-\(E\) sector, with \(H_E=0\) for \(E<0\). At fixed \(E\), the occupations of positive labels form a finite set. The polynomial mode maps between finite-dimensional sectors when \(X_0\) is omitted, and acts as the identity on the spectator factor. Thus every block \(L_m(E):H_E\to H_{E-m}\) extends as a bounded operator and satisfies \(L_m(E)^*=L_{-m}(E-m)\). The polynomial commutator extends to each individual sector by continuity of the blocks.

## 2. Bound the blocks at every energy

For \(m\ge1\), put \(\kappa_m=(m^3-m)/12\) and \(a_E=\|L_m(E)\|^2\). Test the polynomial relation \([L_m,L_{-m}]=2mL_0+\kappa_m I\) on \(x\in H_E\). By adjointness,
\[
   \|L_{-m}(E)x\|^2
   =\|L_m(E)x\|^2+(2mE+\kappa_m)\|x\|^2.
\]
Taking the supremum on the unit sphere and using block adjointness gives
\[
   a_{E+m}=a_E+2mE+\kappa_m,\qquad a_r=0\quad(0\le r<m).
\]
The unit sphere is nonempty at every \(E\ge0\), for instance \(X_1^E\) can be normalized. In particular, when \(E=r+qm\) and \(0\le r<m\),
\[
   \|L_m(E)\|^2=q\kappa_m+2mqr+m^2q(q-1),\qquad
   \|L_{-m}(E)\|^2=a_{E+m}.
\]
This gives \(\|L_{\pm m}(E)\|\le\sqrt{2m+\kappa_m}\,(1+E)\). For an elementary majorant, if \(b_E=\|L_{-m}(E)\|^2\), then \(b_{E+m}=b_E+2m(E+m)+\kappa_m\) and \(b_r=2mr+\kappa_m\). The increment in \(C(E+1)^2\), with \(C=2m+\kappa_m\), is at least \(C(E+m+1)\) and dominates the recurrence increment. This yields the bound for \(b_E\). The lowering bound follows by shifting back \(m\) where \(E\ge m\). The \(m=0\) bound follows from \(L_0=E\) on \(H_E\).

## 3. Extend and identify the domains

In \(\mathcal H=\bigoplus_{E\ge0}^{\ell^2}H_E\), define the closed block-sum mode \(T_m\) by
\[
   (T_m v)_J=L_m(J+m)v_{J+m},\qquad
   \operatorname{Dom}(T_m)=\left\{v\in\mathcal H:
       \sum_E\|L_m(E)v_E\|^2<\infty\right\}.
\]
Use zero blocks wherever an index is negative. Each coordinate of the graph is an equality of bounded maps. The graph is the intersection of these closed equality sets, so \(T_m\) is closed. Finite truncation in energy approximates any vector of its domain in graph norm. Truncation in spectator degree also commutes with each block and converges in graph norm. The remaining subspaces are finite-dimensional and spanned by the complex polynomials, so \(T_m\) is exactly the closure of the corresponding polynomial operator. Testing the adjoint against vectors supported in one energy first forces the \(E\)-coordinate of its value to be \(L_{-m}(E-m)v_{E-m}\). These coordinates form a Hilbert vector exactly on \(\operatorname{Dom}(T_{-m})\). Conversely, on that domain, summing the block adjoint identities is justified by Cauchy–Schwarz in the Hilbert sum. Thus \(T_m^*=T_{-m}\) as closed operators.

For each \(k\ge0\), put
\[
   \mathcal D_k=\left\{v\in\mathcal H:
         \sum_E(1+E)^{2k}\|v_E\|^2<\infty\right\}.
\]
The energy shift and the block bound give
\(\|T_mv\|_k\le C_m(1+|m|)^k\|v\|_{k+1}\), where \(\|\cdot\|_k\) denotes the corresponding weighted norm. Therefore \(\mathcal D_1\) is contained in every individual mode domain, and \(\mathcal D_2\) is contained in every ordered product domain. Conversely, \(T_0\) and \(T_0T_0\) force exactly these two moment conditions when all indices are allowed. The largest common invariant domain is
\[
   \mathcal D_\infty=\bigcap_{k\ge0}\mathcal D_k.
\]
It is dense by polynomial approximation, invariant by the estimate, and any subspace of the common domain invariant under every mode is invariant under \(T_0\). Thus each of its vectors has all \(T_0\) moments.

For \(v\in\mathcal D_2\), all terms in
\[
   (T_mT_n-T_nT_m)v
    =(m-n)T_{m+n}v+\mathbf 1_{m+n=0}\frac{m^3-m}{12}\,v
\]
are Hilbert vectors. At a fixed output energy the identity is the corresponding bounded block identity from the polynomial core. Hence it holds in \(\mathcal H\). In particular it defines an action on the invariant domain \(\mathcal D_\infty\).

The original oscillator cutoffs also converge. In the normalized monomial basis the entries of either signed mode are nonnegative. A cutoff keeps every pure pair term and some mixed terms, so the retained and omitted entries are each dominated by the full block matrix. Applied to the componentwise absolute value of a vector, this proves the same block norm bound for both the retained and omitted operators. The omitted matrix is zero at input energies \(E<c\) for oscillator cutoff \(c\ge1\), by polynomial stabilization. Its weighted output norm on \(\mathcal D_{k+1}\) is bounded by a constant times the weighted input tail for \(E\ge c\), which tends to zero. Uniform boundedness from \(\mathcal D_{k+1}\) to \(\mathcal D_k\) and the triangle inequality then give convergence of consecutive cutoffs in the Hilbert norm on \(\mathcal D_2\).

## 4. One actual infinite state

The normalized vector
\[
   \psi=\sqrt3\sum_{E=1}^{\infty}2^{-E}\frac{X_E}{\sqrt E}
\]
has norm one because \(\|X_E\|^2=E\) and \(\sum_{E\ge1}4^{-E}=1/3\). Exponential decay puts it in \(\mathcal D_\infty\). The relation
\([T_2,T_{-2}]\psi=4T_0\psi+\tfrac12\psi\) displays the central term on an infinite superposition.

The vector \(\sum_{E\ge1}(1+E)^{-1}X_E/\sqrt E\) is in \(\mathcal H\) and outside \(\operatorname{Dom}(T_0)\). Its weighted norm at \(k=1\) diverges. This explains why the operator domains are part of the statement.

## 5. Lean verification

- [Occupation identities](VirasoroOccupation.lean) verify the monomial energy shifts, weight ratio, positivity, and the oscillator adjoint identity on the occupation basis.
- [Energy recurrence](VirasoroEnergyRecurrence.lean) verifies the linear norm bound from the paired block identities.
- [Hilbert domain](VirasoroHilbertDomain.lean) verifies density in \(\ell^2\), smooth-domain invariance, the fact that the second moment suffices for ordered products, closedness of the maximal block graph, and transfer of the charge-one relation from finite support to the dense smooth domain. Its integer indices allow homogeneous shifts without casts. Pad the sectors by zero at negative indices for the Fock application.

The written proof above realizes the completed sectors and identifies the actual FVLT quadratic mode blocks with the hypotheses of the Lean transfer. That full concrete instantiation, the adjoint-domain identification, and convergence of the original oscillator cutoffs remain to be assembled in Lean. The [Nucleus replay record](REPLAY.md) covers the three modules separately. The construction is classical free-boson Hilbert-space theory specialized to FVLT’s modes and normalization. [Related VOA energy-domain treatment](https://arxiv.org/abs/1503.01260)
