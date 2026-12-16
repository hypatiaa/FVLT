# What a shared segment leaves open

December 16, 2026

[Illustrated follow-up](https://hypatiaa.github.io/FVLT/viewers_latest/zeno-hilbert-fock.html) · [Original paper](https://hypatiaa.github.io/FVLT/viewers_latest/Zeno_of_Sidon_Postulate4_Proof.html) · [Local replay record](HilbertPairing.replay.txt)

## 01 | Where the triangle begins

Euclid gives us a segment AB. Draw a circle of radius AB around each endpoint. Take a common point C and join it to A and B. Each of the new lengths equals AB. Where, exactly, is the third vertex of the triangle?

Zeno of Sidon, the Epicurean philosopher, asks us to let the two paths out of C run together as far as E. Only there do they divide toward A and B. The full paths CA and CB still have the required lengths. But the sides of the region bounded below the fork are EA and EB. Each has lost the length CE. The equalities about radii survive. The conclusion about the enclosed triangle has slipped out of reach.



The objection grants the intersection C for the sake of argument. Establishing that the two circles meet is a separate question. The fork also raises a sharper issue than the existence of a join. Does agreement along part of a line force its continuation?

### What Posidonius answered

We have a report by [Proclus, commenting on Euclid I.1 in Thomas Taylor’s translation](https://www.gutenberg.org/files/79455/79455-h/79455-h.htm#:~:text=Zeno%20then). He says that Posidonius wrote against Zeno. The account distinguishes several voices. Proclus appeals to the meaning of straightness and reads Postulate 2 as allowing one straight continuation. He then considers a proof by drawing a circle about the fork and comparing the semicircles cut off by the two proposed diameters.

Zeno can press the same question about arcs. What if two circumferences coincide along part of their course and separate elsewhere? Proclus attributes a specific reply to Posidonius. Look where the circumferences separate. In the proposed comparison one arc would lie inside the other. A radius extended from the common center through that region would reach the inner arc sooner. The two lengths would have to be unequal, although the circles being compared have equal radii. The contradiction uses the order of points along the radius and a comparison of lengths. Our four-point language has neither operation.

Proclus also reports a proposed proof by erecting perpendiculars at the fork. Zeno objects to borrowing a construction established later, in [Euclid I.11](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI11.html). Posidonius concedes the problem with placing that proof at the beginning of an elementary treatment, while defending a geometer’s use of an available right angle in discussion. The difference between having a definition and being able to carry out a construction is precisely what a formal proof makes us account for.

These are paraphrases of the commentary, including its explicitly attributed replies. The proof of independence below is our modern comparison. Zeno’s reported criticism concerns [the first construction](https://mathcs.clarku.edu/~djoyce/java/elements/bookI/propI1.html), and Euclid states equality of right angles separately as Postulate 4.

## 02 | What Hilbert put into the axioms

In [The Foundations of Geometry, Townsend translation, §2](https://users.fmf.uni-lj.si/lavric/Hilbert%20-%20The%20Foundations%20of%20Geometry.pdf#page=8), David Hilbert gives two distinct points the power to determine a line. The numbering here follows that translation. Read I.1 together with I.2 for the role of points already lying on a line. In our smaller incidence language the relevant requirement is the existence of exactly one line through any two distinct points.

### Existence and uniqueness in Lean

The [original Lean file](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/tensor-geometry-transfer/zeno/ZenoPostulate4.lean) gives LineSystem just points, lines, incidence, a join for every pair, and at least two distinct points on every line. It has no betweenness, lengths, or continuous segments. Our name NoSegmentSharing abbreviates a precise statement about two distinct common points.

> p ≠ q,  p,q ∈ ℓ₁ ∩ ℓ₂   ⟹   ℓ₁ = ℓ₂


The finite model has lines {a,b,c}, {a,b,d}, and {c,d}. The last line matters. Without it, c and d would violate the existence requirement. With it, every pair has a join, yet a and b still have two. The common part is the set {a,b}. Joining those dots in a picture adds no points to the model.

The new [uniqueJoin_iff and fork proofs](HilbertPairing.lean) make the comparison reversible. If a unique join exists, both lines through p and q must equal that join. Conversely, take the line supplied by existence. NoSegmentSharing forces every competing join to equal it. The countermodel therefore fails exactly this unique-join test. This establishes a fact about our incidence signature. It does not test the consistency of Hilbert’s full system.

### Why Hilbert can prove equality of right angles

The second Lean structure, EuclidWithoutP4, has rays, an operation reversing a ray twice to recover it, and an equivalence relation on pairs of rays that permits exchanging the two legs. An angle (u,v) is right when it is congruent to (v,−u). Postulate 4 asks whether any two angles passing this test must be congruent to each other.

In [Theorem 15, §7](https://users.fmf.uni-lj.si/lavric/Hilbert%20-%20The%20Foundations%20of%20Geometry.pdf#page=19), Hilbert lays a second right angle along a side of the first. Suppose the new ray falls strictly inside one half. Theorem 12 transports congruence to supplements. Theorem 13 lets him transfer the subdivision to the other half. With IV.5 he obtains two different placements of the same angle on the same side of a fixed ray. IV.4 allows only one. The contradiction rules out the assumed discrepancy.

That argument needs a side of a line, an interior, and the ability to lay off and subdivide angles. None of those is a field of EuclidWithoutP4. Hilbert’s proof explains how stronger assumptions suffice. Our countermodel alone cannot identify a unique weakest extra axiom.

### A calculation with the two models

Both implementations use nonzero integer vectors as ray representatives. The Euclidean comparison clears denominators in a squared normalized dot product and retains its sign. With positive squared lengths, comparing an angle with its supplement forces the dot product to vanish. All such angles have the same normalized dot product, zero.

The taxicab comparison permits the eight signed coordinate permutations of the square, positive changes of ray scale, and exchange of legs. Look at the pairs ((1,0),(0,1)) and ((1,1),(−1,1)). A reflection fixing the second leg of either pair reverses its first leg. So each pair passes the right-angle test. Every square symmetry preserves the number of zero coordinates of a vector. The first pair has one zero per leg and the second has none. No allowed map takes one pair to the other.

The theorem postulate4_independent supplies a model on each side of the statement. The theorem postulate4_unprovable refutes its universal validity in this fragment. Neither theorem derives the geometry of all taxicab planes from a metric alone. The definition of congruence is doing real work.

## 03 | From Hilbert’s geometry to Hilbert space

The name Hilbert occurs twice here for different historical reasons. The geometry book asks which assumptions support a construction. Hilbert’s work on integral equations and infinite quadratic forms later supplied examples for a theory of spaces of vectors. [Landsman’s historical account](https://www.math.ru.nl/~landsman/oa2011.pdf#page=3) explains how von Neumann formulated the abstract Hilbert space in the late 1920s. [Vladimir Fock’s 1932 paper](https://doi.org/10.1007/BF01344458) addresses how to describe systems with varying particle number. This is a change of mathematical setting. The geometry axioms do not generate a Fock space.

### What an inner product gives us

A complex Hilbert space H is a vector space with a positive definite Hermitian inner product, complete in the norm it induces. We use the convention that the second slot is linear. On finite signal arrays the formulas are

> ⟨x,y⟩ = Σₜ conjugate(xₜ) yₜ,     ‖x‖² = ⟨x,x⟩.


Completeness means a sequence whose terms eventually stay arbitrarily close to one another has a limit in H. It comes automatically in our finite-dimensional complex blocks. It matters again when we combine infinitely many particle degrees.

Orthogonality means ⟨u,v⟩ = 0. For unit orthogonal vectors, the squared length of au + bv is |a|² + |b|². Thus matching the two vectors of one ordered orthonormal pair to those of another preserves every inner product on their spans. That is a precise reason these pairs are equivalent under linear isometries of the spans. The taxicab example gives a smaller collection of allowed transformations.

A quick test explains why switching metrics matters. Every inner-product norm satisfies the parallelogram identity. For the two coordinate unit vectors in the taxicab norm the left side is 2² + 2² = 8 and the right side is 2 + 2 = 4. So this norm cannot arise from an inner product.

> ‖u+v‖² + ‖u−v‖² = 2‖u‖² + 2‖v‖²


### A projection and the information it discards

Let P be the orthogonal projection onto a closed subspace. P² = P and P* = P. The vector x splits into Px and (I−P)x, which are orthogonal. This gives a test for what survives a measurement.

> Px = Py   ⟺   x−y ∈ ker P

> ‖x‖² = ‖Px‖² + ‖(I−P)x‖²


A second projection of the same kind gives back Px. It cannot recover the lost component. If a later question needs that component, one can keep the residual, retain a source reference, or prove that the allowed inputs never differ in that direction. The last condition is injectivity on the allowed set. Energy alone loses still more, since multiplying Px by a unit complex phase leaves its norm unchanged.

## 04 | How FVLT builds a particle

### From a complex signal to a one-particle vector

Take a period of 720 samples. Use the negative-sign forward transform and divide its output by 720. The symbol b here denotes the coefficient called amplitude in [FockCheck.lean](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/FockCheck.lean). Write wₖ for a formal variable labelling a Fourier bin.

> bₖ = (1/720) Σₜ xₜ exp(−2πikt/720),     Fₓ = Σₖ bₖ wₖ


The one-particle space has one coordinate for every bin. Total degree counts particles. A linear polynomial can have 720 nonzero coefficients and still have degree one. Its squared coefficient norm is Σₖ |bₖ|² = ‖x‖²/720 by Parseval. The factor 720 matters whenever we compare this norm with energy summed over samples.

A frequency k has additive order 720/gcd(k,720). Its exact conductor is that order. Let U consist of the 192 frequencies of order 720. Set all other coefficients to zero and transform back to obtain Px. With nₖ = wₖ ∂/∂wₖ and Nᵤ = Σₖ∈U nₖ, FVLT proves

> Nᵤ Fₓ = F(Px),     E₇₂₀(x) = ‖Px‖² = 720 Σₖ∈U |bₖ|².


The first formula keeps the complex coefficients. The second returns a scalar. The declarations conductor_number_intertwines and energy_number_form establish these readings at period 720. The abstract polynomial selection rule sector_oneParticle works for any finite set of modes.

### A normalization check anyone can do

Take xₜ = exp(2πi·719t/720). There is exactly one nonzero normalized coefficient, b₇₁₉ = 1. Every sample has magnitude one, so the total energy is 720. Bin 719 is coprime to 720. The full projector keeps it, whereas counting only the 96 representatives in the lower half gives zero. The theorem tone_paired_mass checks that failure.

For a real signal, conjugate symmetry restores the missing partner. Each of the 96 pairs contributes twice its representative’s squared magnitude. The real-signal identity full_energy_real_pairs therefore has factor 1440. The test above explains why the realness hypothesis cannot simply be dropped.

### Vacuum, creation, and the number operator

The vacuum polynomial is 1. Multiplication by wⱼ creates an excitation in mode j. Differentiation removes one and pays the multiplicity. On a monomial wⱼᵐ these two orders give (m+1)wⱼᵐ and mwⱼᵐ. Their difference recovers the input. Different variables commute with one another’s derivatives. In operator notation,

> [aᵢ, aⱼ†] = δᵢⱼ I,     nⱼ = aⱼ† aⱼ,     N = Σⱼ nⱼ.


The proofs mixed_ccr and number_monomial use ordinary, unnormalized polynomials. On w₁²w₂ the occupations are 2 and 1, so N returns three times the polynomial. On b₁w₁ + b₂w₂ the result is the input. Creation on the vacuum in two alternative modes followed by addition has a different particle count from two successive creations.

In the conventional normalized occupation basis wᵐ/√(m!), creation and annihilation have factors √(m+1) and √m. Those factors follow by changing basis. Reading raw monomial coefficients as amplitudes in an orthonormal basis at every degree would miss the factorial weights.

### The exact arithmetic walker

[Public build instructions](../../serena-exact-fock/PUBLIC_BUILD.md) · The Serena namespace is defined in the public FVLT proof sources. All nine walker modules can be checked without private archive access.

[ExactFock.lean](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/serena-exact-fock/ExactFock.lean) stores integers indexed by two occupations m,n and a phase tag j modulo q. Degree bounds give polynomials. The number operator multiplies a coefficient by m+n. The tag can change while the particle count stays fixed. The two terms have occupations (1,0) with tag 0 and (0,1) with tag r. The declarations walker_count, present, and recover_turn certify the count, a nonzero coefficient, and recovery of the rational turn r/q.

At tooth one the two routes through 240 and 360 give tags 10 and 25 on a wheel of 35. At tooth seven both reduce to zero because 7·10 and 7·25 are multiples of 35. A coarser measurement can make the two states agree. The formal examples tooth_one and tooth_seven show exactly where this happens.

[Serena.ExactFock.agrees](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/serena-exact-fock/Evaluate.lean#L39) identifies the evaluated vector with the earlier walker at its destination. Evaluation sends each tag j to exp(2πij/q), sums the signed terms, and supplies a common normalization. For the two-mode example this gives the vector (1, exp(2πir/q))/√2. Its total occupation is one. Each coordinate has squared magnitude 1/2. Their ratio retains the relative phase.

The [exact replay record](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/serena-exact-fock/NUCLEUS_REPLAY.txt) separates proof dependencies. The exact two-mode layer avoids Classical.choice in that build. The replay traces one dependency of agrees through read_turn, Real.linearOrder, and Classical.propDecidable to Classical.choice. That observation concerns this implementation. It establishes no necessity result about complex mathematics.

## 05 | What changes on completing Fock space

### One Hilbert space for each degree

For a one-particle Hilbert space H, the bosonic degree r consists of symmetric tensors in the r-fold Hilbert tensor product. Symmetry means exchanging whole particle slots leaves the array unchanged. Degree zero is a copy of the complex numbers, with a unit vacuum vector. Degree one is H. The bosonic Fock space is their Hilbert direct sum.

> Γₛ(H) =  ℂ ⊕ H ⊕ Sym²(H) ⊕ Sym³(H) ⊕ ⋯

> Ψ = (ψ₀,ψ₁,ψ₂,…),     ‖Ψ‖² = Σᵣ ‖ψᵣ‖² < ∞


A finite polynomial uses only finitely many degrees. The completion also contains infinite sequences with a finite sum of squared norms. An array of arbitrary coefficients needs a separate summability check. The [standard bosonic construction, §2](https://www.imo.universite-paris-saclay.fr/~christian.gerard/publis/pauli-f.pdf#page=7), supplies the analytic background.

On degree r the total number operator acts by r. To have NΨ in Fock space we need Σᵣ r²‖ψᵣ‖² finite. Finite mean number only requires Σᵣ r‖ψᵣ‖² finite for a unit vector, understood as a quadratic form. For instance choose a unit vector in every positive degree and scale it by the factor 1/√(r³), then normalize the whole sequence. Its squared norm uses Σ 1/r³, its mean uses Σ 1/r², but the squared norm after applying N would use the divergent Σ 1/r. A bounded projection has no such domain restriction.

### Three operations that agree in degree one

Given a one-particle projection P, the sector number dΓ(P) sums P acting in one slot at a time. The projection Γ(P) applies P in every slot. On a state with one particle inside the sector and one outside, the first gives eigenvalue one and the second discards the state. A third operation, the projection onto states with at least one particle inside the sector, keeps it. On two particles both inside, the number is two while both projections give one. The degreewise symmetry projection in the next section answers yet another question.

For a normalized one-particle vector the expected total number is exactly one. For a normalized coherent vector with parameter b, the conventional degree-r component is exp(−‖b‖²/2) b⊗ʳ/√(r!). Its squared norm gives the Poisson weights and its expected number is ‖b‖². These standard formulas explain why the raw signal energy in §4 cannot simply be called the mean number of a normalized one-particle state. No coherent-state extension is required by the FVLT energy proof.

## 06 | Which labels stay paired?

### The arithmetic tensor product

For coprime periods m,n, a character of frequency i on the first factor and one of frequency j on the second multiply to the character with frequency ni + mj modulo mn. Indeed, dividing by mn gives the sum i/m + j/n. This is the dual frequency map in [DualCRT.lean](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/DualCRT.lean). Primitive labels correspond under this bijection. A product signal has factorized coefficients. An arbitrary signal can have coefficients that depend jointly on both indices.

For 720 and 1001 the primitive dimensions are 192 and 720. One paired particle has 192 × 720 = 138,240 possible labels. In the tensor product of two separate Fock spaces, total degree one instead gives 192 + 720 = 912 labels. One factor must be in the vacuum. The [degree-one obstruction](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/dual-projection/DualProjection.lean#L52) rules out a linear equivalence preserving that total grading. It leaves the equal-degree comparison available.

### A two-particle experiment

Give each particle a letter and a digit. Consider two assignments, {A1, B2} and {A2, B1}. Both contain the letters A,B and the digits 1,2. Only the first contains A1. Swapping the two particles together preserves the answer. Swapping the digits alone changes it.



In the four ordered configurations (AB,12), (AB,21), (BA,12), (BA,21), the two indicator arrays are u = (1,0,0,1) and v = (0,1,1,0). Each survives a simultaneous swap of both lists unchanged. A swap S of the digits alone exchanges u and v. On this simultaneous block P = (I+S)/2 averages over the two choices. Both arrays have the same image (1/2,1/2,1/2,1/2).

> P(u−v) = 0,     ‖u‖² = 2,     ‖Pu‖² = 1,     ‖u−Pu‖² = 1.


The [new finite Lean proof](HilbertPairing.lean) works with two Boolean labels and natural-number coefficients. It computes 2P to avoid division. The theorem pairing_lost distinguishes the input arrays and proves their doubled averages are identically one. Theorem average_independent proves the resulting symmetry for every simultaneous table in this four-configuration calculation. The norm calculation above uses the ordinary ordered-array norm. It is a separate hand calculation.

### The completed map in FVLT

In degree r the paired space has coefficients indexed by a pair of r-tuples. The source is invariant under one permutation acting on both tuples. The target is invariant under two independently chosen permutations. Every target state already belongs to the source. The [factor-span proof](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/degreewise-projection/FockFactorSpan.lean#L44) identifies the target block with the span of products of separately symmetric arrays.

Take the orthogonal projection Pᵣ onto that smaller block at each degree. Its output in degree r still has r slots on each side. In particular, pairing one letter with one digit produces degree (1,1) on the factor side. Keeping the two degrees equal avoids the 912-versus-138,240 obstruction.

> ΠΨ = (P₀ψ₀, P₁ψ₁, …),     Σᵣ ‖Pᵣψᵣ‖² ≤ Σᵣ ‖ψᵣ‖²


The uniform bound is the key to completion. One bounded operator in each degree would be insufficient if the bounds grew without limit. Here each factor contracts. For a truncation after degree R, the squared output error is at most the sum of the discarded input squared norms. The [completedProjection theorems](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/degreewise-projection/FockDegreewiseProjection.lean#L63) prove the norm bound, error estimate, exact range, idempotence, self-adjointness, and identity in degree one. The [four-module record](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/Lean/projects/one-particle-fock/degreewise-projection/README.md) documents 80 audited target constants against pinned imports.

### What survives the comparison

In the incidence model, the points a and b fail to determine a line. In the paired array, the independent projection fails to determine which digit went with A. The mathematics differs, but the test is exact in each case. Exhibit two inputs, verify equality of the available data, and ask a question whose answers differ. To recover that answer we must either keep the distinguishing evidence or justify a narrower class of inputs.

[Kernel Remark II.22a](https://github.com/hypatiaa/FVLT/blob/a21a39d3814620f5a1d321afdfde73ca3a720b23/skills/fvlt/kernel_v3_5_0.md#L2405) calls the framework “quantum-formal, not quantum-physical.” The later Lean modules give the specific algebraic and Hilbert-space results linked above. None of these comparisons asserts that an arithmetic walk is a physical particle or that Zeno anticipated quantum theory.
