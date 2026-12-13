# Boolean generation on the primes

**Scope.** These three modules extend the [five prime-boundary modules](https://github.com/hypatiaa/FVLT/tree/700b0cc59aeeb618a67aafe29710084e81b9502d/Lean/projects/prime-boundary). The namespace is `FVLT.PrimeBoundary`. The proofs use Mathlib, with no assumption of CH, its negation or a transcendence conjecture.

Write $P$ for the primes, $D$ for all finite subsets of $P$, and $B(G)$ for the least set algebra containing $G$. Mathlib's `MeasureTheory.generateSetAlgebra` closes under the empty set, complement and binary union. Intersection, set difference and symmetric difference follow. Complements are taken in $P$.

## 1. Finite Boolean operations

$$
B(D)=\{S\subseteq P:S\text{ is finite or }P\setminus S\text{ is finite}\},
\qquad |B(D)|=\aleph_0.
$$

Complement swaps the two cases. The union of two finite sets is finite, and a union with a cofinite member is cofinite. Conversely every cofinite set is the complement of a generator. This proves minimality. For example, all primes except 2 and 3 form an infinite member of the algebra. The presence of infinite members alone does not force an uncountable family.

The lemma `squarefree_supports` identifies $D$ exactly with the supports of the earlier squarefree bit vectors, including the empty support of 1.

## 2. Countable Boolean operations

$$
\sigma(D)=\mathcal P(P),\qquad |\sigma(D)|=2^{\aleph_0}.
$$

Every subset of the primes is a countable union of singleton primes. In Lean, `sigma_full` proves that `MeasurableSpace.generateFrom finiteSelections` is the top measurable space **on the primes**. Its measurable sets are the points of the Boolean cube when represented by characteristic functions. This is distinct from generating a sigma algebra of subsets of the cube.

## 3. Arbitrary cardinal generation

For any underlying type and infinite generating family $G$ of subsets,

$$
|B(G)|=|G|.
$$

The lower bound follows from inclusion. For the upper bound, the normal form in Mathlib's `MeasureTheory.mem_generateSetAlgebra_elim` represents a member as a finite union of finite intersections of generators or their complements. Adding complements preserves an infinite cardinal. Taking the family of finite subfamilies twice also preserves it. Evaluating these expressions cannot increase their cardinality.

For a family $G$ of extra prime selections, including an empty or finite family, Lean proves

$$
|B(D\cup G)|=\max(\aleph_0,|G|).
$$

Consequently a set algebra of prime selections containing $D$ and of cardinality $\kappa$ exists **if and only if** $\aleph_0\leq\kappa\leq 2^{\aleph_0}$. For the reverse implication choose $\kappa$ distinct subsets of $P$ and generate the algebra together with $D$. No claim is made that there is a cardinal strictly between the endpoints.

### Exact connection to CH

The theorem `ch_iff_no_intermediate_algebra` proves that CH is equivalent to the nonexistence of a set algebra containing $D$ whose cardinality is strictly between the endpoints. If the continuum exceeds $\aleph_1$, the spectrum theorem supplies an algebra of size $\aleph_1$. If the continuum equals $\aleph_1$, no size strictly between the endpoints exists. The equivalence does not decide CH.

The earlier result about [limits of divisibility chains](OBSERVATIONS.md) uses a different closure condition. All the algebras above realize the same finite patterns because each contains $D$. Requiring all squarefree divisibility-chain limits forces the full cube. Having continuum cardinality by itself does not assert equality with that cube.

## Lean entry points

| Module | Declarations |
|---|---|
| [BooleanGeneration](FVLT/BooleanGeneration.lean) | finiteParts_card, generated_card |
| [BooleanPrime](FVLT/BooleanPrime.lean) | squarefree_supports, finiteSelections_card, finiteCofinite_algebra, finite_boolean_closure, finite_boolean_card, finiteCofinite_card, sigma_full, sigma_selections_full, sigma_card, boolean_sigma_gap |
| [BooleanSpectrum](FVLT/BooleanSpectrum.lean) | with_finite_card, boolean_spectrum, ch_iff_no_intermediate_algebra |

See [README](README.md) for reproduction and [CHECKS.txt](CHECKS.txt) for axiom reports and per-module kernel replay against imports.
