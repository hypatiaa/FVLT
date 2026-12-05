# Liu step 1 · Norm-fibre normalization and first-lift unfolding

The proof files in this package use the pinned Mathlib and ordinary hypotheses on the spaces, functions, and measures. They derive parts of the construction of the common family without a zero-free assumption.

## Equation (26)

- [LiuRealNormFibre.lean](LiuRealNormFibre.lean) proves an equality of measures. In real dimension \(2k\), for \(k\ge 1\), the pushforward of Euclidean volume under \(y\mapsto\lVert y\rVert^2\) has density \(\pi^k t^{k-1}/(k-1)!\) on \(t>0\). The proof compares the mass below \(t\), a closed-ball volume, to the integral of the density. It uses ordinary Euclidean volume, including ordinary area in real two-dimensional coordinates.
- [LiuQuadraticFrequency.lean](LiuQuadraticFrequency.lean) proves \(\operatorname{Tr}_{E/F_0}(ua/2)=ua\) for base-field \(u,a\), and applies trace transitivity to the Fourier phase. This also applies to split degree-two algebras and characteristic-zero dyadic local fields. The \(1/2\) belongs inside the trace. The lemma on additive Haar uniqueness derives the multiplier \(\sqrt{N(\mathfrak d_v)}\) from the inverse-different index and the integer-ring mass. A separate lemma proves the explicit right inverse to the linearized norm at a nonzero norm value, given a trace-one scalar.

These inputs supplement the earlier scalar discriminant rewrite. The remaining §13.3 construction must instantiate the finite test \(F_t\) on the actual marked lattice, identify the self-dual local masses and finite density \(D_f(F_t,\beta)\) with the adopted vector and frequency measures, and apply the one-vector Siegel formula to the actual class average. At places where the paper needs an *integral* trace-one scalar, the unramified or split local arithmetic must supply it. [Liu §13.3](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L7945) · [Previous Eq. (26) module](../RH_LIU_FOUR_REMAINING_INTERFACES_v0_1_20261204/LiuPartIIEquations26to29.lean#L50)

## First lift on the original source

The required equality in the original source and target Petersson measures is

\[
w_0\langle A_i x,A_i y\rangle_T
= \frac{C_i}{B_\xi}\langle x,V_i y\rangle_S .
\]

Here \(A_i=a_{i,0}j_i\), \(y\) is in the full marked source \(W\), and the left test \(x\) can have any finite level of the same original real type. \(V_i\) is the independently defined off-support translation series. The original Haar measures supply \(C_i\), including the target quotient volume. [Liu Prop. 34.1](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L22955) · [Liu §44.1](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L31512)

1. [LiuNongraphCutoff.lean](LiuNongraphCutoff.lean) proves compact-open vanishing for a whole test under locally constant multipliers. The proof uses compactness to select finitely many multipliers and removes the part on which each acts away from one. This implements the support partition in Liu §40.2.1 on a local test. In the split Schrödinger model a left-invertible matrix \(X\) ensures \(Xc\ne0\) for a nonzero transported source vector \(c\). A suitable \(Z\) then gives a nontrivial value of the trace character.
2. [LiuFirstLiftUnfold.lean](LiuFirstLiftUnfold.lean) unfolds the whole countable-lattice periodization on a fundamental domain, with the ambient Haar measure kept throughout. Starting from the evaluated doubled kernel, it proves the equality to the ambient integral of the oscillator coefficient against the source Petersson correlation. The substitution is \(a=g'^{-1}\delta g\). Left automorphy of \(y\) permits this substitution without requiring the left test to be fixed by the same level. The core accepts the needed absolute integrability on the product. A corollary proves those conditions when \(y\) is bounded and the oscillator coefficient is integrable.
3. [LiuMarkedPointMass.lean](LiuMarkedPointMass.lean) constructs the marked point \([I_r;0]\) and its left inverse. For the unit-mass matrix box its overlap is \(B_\xi^{-1}\) at the identity residue matrix and zero elsewhere. Uniform averaging over the invertible residue matrices gives the exact marked factor \(1/(w_0 B_\xi)\), for arbitrary finite commutative residue rings. Applying this to the original local Haar integrals still requires the identification of the uniform pushforward along reduction and the unit splitting factor on the fixing subgroup.

### First remaining global identity

For the actual pair of independently translated Schwartz–Bruhat tensors \(\Phi_{g,g'}\), prove that the doubled target theta integral equals the graph sum in Liu’s normalization:

\[
\int_{[H]}\overline{\theta_{f'}(g',h)}\,\theta_f(g,h)\,dh
=\operatorname{vol}([H])
\sum_{\delta\in U(S)(F_0)}
\langle f',\omega_b(g'^{-1}\delta g)f\rangle .
\]

The formal unfolding consumes this pointwise identity. The split local vanishing consumes the invariance of the actual zero-term functional under the indicated Heisenberg multipliers. The next step is to build those inputs from the mixed realization and the all-Schwartz Siegel–Weil theorem, then show disintegration yields the original real rank-one coefficient and the independent off-support series. Strict positivity of its real factor also requires the actual harmonic to survive the formal-degree projection.

The classical source check gives Weil’s type (I2) with parameter \(1/2\), so the absolute convergence range for a target of rank \(d\) and Witt index \(j\) is \(d-j>r\). The strict-range formula has \(d>2r\). Both inequalities hold at Liu’s \(d=6r\), \(r>0\), and \(j\le d/2\). The relevant identity is on Schwartz–Bruhat data with probability quotient Haar. Liu restores the target volume for the original Haar measure. Yamana’s theorem has the same strict-range coefficient one, with his stated archimedean polynomial-Fock section space. For arbitrary independent real translates the all-Schwartz invocation is the Weil step. [Liu §40.2.1](../LIU_2611_38136_SOURCE_20261201/liu_all.txt#L28356) · [Weil §§51–52, English translation](https://people.math.wisc.edu/~yluo237/papers/notes/Weil_1965_translation.pdf#page=59) · [Yamana, Theorem 2 and local notation](https://msp.org/pjm/2013/264-1/pjm-v264-n1-p11-p.pdf#page=4)

## FVLT toolkit

The Lean work needs a reusable adelic measure layer for the original restricted products, fundamental domains, and norm-fibre gauges. The most useful FVLT diagnostic would be an exact local norm-fibre pushforward for compact-open test functions. It would record the local ring and split type, reduction depth, norm map, vector box normalization, and dual frequency normalization. For each occupied residue class it would return an exact weighted mass and show which masses persist under refinement, with singular fibres tracked separately. This would give the existing Gram and Cartan tools normalized inputs to check. Finite refinement alone leaves the limit, the all-Schwartz formula, and the actual theta-lift identity as mathematical obligations.

Step 2 remains the construction of one witness across all sufficiently large cutoffs. Its lower bound already has a product-formula Lean proof from the shared tuple’s estimates. The results here supply parts of those estimates and the first-lift derivation. [Shared determinant package](../RH_LIU_SHARED_PRODUCT_WITNESS_20261204/REPORT.md) · [Exact eventual witness](../RH_LIU_SERNAU_ASSEMBLY_v0_5_20261202/PartIItoVInterface.lean#L118)

## Nucleus replay

The source build ran with warnings as errors under Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The strict checker replayed all 53 target constants in the five new modules against the pinned compiled Mathlib. The receipts show zero failures, unsafe or partial declarations. The reported axioms are subsets of `propext`, `Classical.choice`, and `Quot.sound`. Source imports are all Mathlib, and the statements specify the ordinary arithmetic, compactness, integrability, and graph-evaluation premises used by each deduction.

| Module | Target constants | Receipt |
|---|---:|---|
| LiuRealNormFibre | 20 | [Kernel replay](evidence/LiuRealNormFibre.kernel.json) |
| LiuQuadraticFrequency | 4 | [Kernel replay](evidence/LiuQuadraticFrequency.kernel.json) |
| LiuFirstLiftUnfold | 8 | [Kernel replay](evidence/LiuFirstLiftUnfold.kernel.json) |
| LiuNongraphCutoff | 8 | [Kernel replay](evidence/LiuNongraphCutoff.kernel.json) |
| LiuMarkedPointMass | 13 | [Kernel replay](evidence/LiuMarkedPointMass.kernel.json) |

Build each file in a Lean environment with the pinned Mathlib on `LEAN_PATH`. The independent replay used `IndependentFVLTReplay436.lean` with SHA-256 `c5d0b3ca719c36ea6939e0108469fe3597e9906c6fa7892f4f45481e055f548f`. [Manifest](SHA256SUMS.txt)
