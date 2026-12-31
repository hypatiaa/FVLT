# What survives in the signed reconstruction?

Proposed hand argument for review. The conclusion is a necessary condition for a fixed power saving in the **single signed combination**. It does not assume a maximum bound on individual rotations.

Use [ProductArc](ProductArc.md) with m=ceil(log n), and let S(n) be the sum of W_k times the actual signed coefficients of its polynomial P. Sum inside each ordered pair first. Since |1−P(z)|≤2^(−m) on the arc,

    |S(n)−W₀(n)| ≤ 2n² exp(−m log 2).

Thus existence of a fixed power saving is equivalent for S and W₀. This error also disappears on every fixed exponential scale below. All pairs have their original weights. There is no matching or spending of endpoint capacity.

## A necessary condition

If |S(n)| ≪ n^(2−δ) for any fixed δ>0, then along zeta zeros β+iγ with γ tending to infinity,

    (1−β)(log γ)^(2/3)(log log γ)^(1/3) → ∞.

This would exclude zeros in every fixed multiple of the classical Vinogradov–Korobov width eventually. It would not by this argument exclude zeros in a fixed strip. No RH, GRH, principal window or known power saving is used.

Suppose to the contrary that the displayed expression is bounded by a fixed C≥1 along a sequence. Set B=log γ, N the nearest integer to exp(B^(5/3)(log B)^(1/3)), L=log N, D=B/L. Then (1−β)L≤(C+o(1))B. We claim that somewhere on N≤n≤2N,

    |W₀(n)|/n² ≥ exp(−(2C+1+o(1))B)

along a subsequence. Since B=o(L), this contradicts any fixed saving.

## Contours with a fixed larger margin

Use [StripResidues](StripResidues.md) through the continuous density replacement only. Here B has the normalization just specified. Fix A=10(C+2), T=exp((A+2)B). Choose the left edge in [1−(A+1)D,1−AD] and height in [T,2T], avoiding zero coordinates by 10/L. The same proof applies as follows.

* [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2) bounds the number of zeros with real part ≥1−100(A+2)D and absolute height ≤4T by a constant depending on A. The width times (log(4T))^(2/3)(log log(4T))^(1/3) stays bounded. This also permits both edge choices.
* In the reciprocal estimate of StripResidues replace D in the disk radii and center offset by (A+2)D. The removed zeros are still in the counted region. [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) applies with ((A+2)D)^(3/2) log(4T) bounded. Thus R(s)=1/[ζ(s)(1−2^(−s))(1−3^(−s))] costs at most L^O(1) away from the disks of radius 1/L around zeros. All constants may depend on A.
* Truncated Perron at half-integers and subtraction give prefix error O(N L^O(1) exp(−AB)) throughout [N,2√3 N]. Integrate the residue density in each variable successively as in StripResidues. Each row is a constant plus one interval, and each measure has total variation O(N L^O(1)). No derivatives of the product cutoff are needed.

Write l=log √3, a=log(3/2), b=log 2, t=log(n/N). The resulting formula for W₀(n)/n² up to O(L^O(1) exp(−AB)) is

    Q(t) = ∫∫ e^(u+v) G(t+u) G(t+v) [1+1{a<u+v≤b}] du dv

over [0,l]², where G(w) is the sum of residues of R(s)(N exp w)^(s−1) at the enclosed zeros. Keep every interaction, without discarding an edge.

## Normalization stable under collisions

Pass to subsequences with a fixed number of poles including multiplicities and with every ordinate difference either converging or diverging in modulus. Group bounded differences together. Every absolute ordinate tends to infinity by compact nonvanishing on the 1-line. In a group choose an ordinate g and write its contribution as exp(igw) F_g(w). If the group has multiplicity r, F_g is annihilated by the monic differential operator with roots λ=ρ−1−ig counted with multiplicity. These roots stay bounded and converge to purely imaginary limits.

Let J_g be the largest absolute derivative at zero of orders 0 through r−1. Put M=max_g J_g/√|g|. For the group containing the target take g=γ. Apply at zero the polynomial in differentiation with all group roots except one copy of the target. Its coefficients are bounded. By taking residues the result is exactly

    N^(ρ−1) [ R(s) ∏_{ρ' in group}(s−ρ') ] at s=ρ.

This works also for a repeated pole. The bracket has modulus ≥ L^(−O(1)). Indeed divide ζ by the factors for all zeros within D of ρ. They are all enclosed and in this group by the left margin and height choices. On radius 2D the quotient is at most a power of L by Ford and the factor distances ≥D, so the maximum principle gives the same upper bound at ρ. The remaining group factors there have modulus ≥D, and the two local Euler denominators are bounded above. Consequently

    M² ≥ exp(−(2C+1+o(1))B).

Set P_g=F_g/(M√|g|). The initial jets are bounded and one is of unit modulus. After another subsequence these profiles converge with all derivatives on compact real intervals by the companion matrix exponential for the monic differential equation. At least one limit is nonzero. This step avoids any uniform separation assumption or division by small differences of zeros.

## The two sloping edges

Expand Q/M² using G/M=Σ √|g| exp(igw) P_g(w). All bounds below are uniform for 0≤t≤log 2. For a pair g,h take |h|≥|g|. Integrate first in v against exp(ihv), splitting at the finitely many changes in the endpoints. Two integrations by parts give the first boundary terms and error O(√|gh|/|h|²)=o(1). Fixed horizontal boundaries have remaining frequency g and hence contribute O(1/√|gh|). Sloping boundaries v=r−u have remaining frequency g−h. Distinct groups therefore contribute o(1), since √|gh|/|h|≤1. This includes conjugate groups.

For a single group the surviving term is exp(2igt) times

    sign(g)/i · [ e^b exp(igb) J_b(t) − e^a exp(iga) J_a(t) ],
    J_r(t) = ∫ P_g(t+u) P_g(t+r−u) du,

with intervals [b−l,l] and [0,a] respectively. Both have length a. Take subsequential limits of the unit phases and signs. For a nonzero limiting profile write it as a finite sum of polynomials times exp(iνt) with distinct real ν. Choose the largest ν, with polynomial degree j and leading coefficient p. Only its square contributes at frequency 2ν. The coefficient of t^(2j) there in each limiting J_r is a p² exp(iνr). The two weighted magnitudes differ because e^b=2 and e^a=3/2. Thus this limiting envelope cannot vanish identically.

Different doubled carriers have diverging differences. Integrating the squared modulus on [0,log 2], cross terms tend to zero by integration by parts on the smooth limiting envelopes. The limiting integral is strictly positive. The leading sum has derivative O(T) by the bounded profiles. The integer t-grid has mesh O(1/N), with T/N→0. Its maximum therefore stays bounded below too, since the expansion error is uniformly o(1) after normalization. The Perron error divided by M² tends to zero by the choice of A. This proves the claimed subsequence lower bound.

## Interpretation

The hypothetical zeros are not asserted to exist. The result tests the actual signed combination even if different rotations almost completely cancel. The unequal edge weights prevent complete suppression of a bounded group of near-line poles over an entire dyadic block. The argument uses a bounded pole count only at fixed multiples of the indicated width. Extending this compactness step to a growing number of poles would require new quantitative estimates. No fixed saving or uniform linear estimate is established.

## Formal status

[Nucleus Lean source](SignedEdges.lean) and [replay log](SignedEdges.log). Six declarations checked. No estimate of arithmetic cancellation is used in the finite identity. For h = sqrt(3)n and r = 2n/sqrt(3), B the sum on (n,h] and A on (r,h], let H(l,p) be the weighted sum on x,y>l with xy<=p. On the same finite support with arbitrary real weights,

    W = 2 B^2 - A^2 + H(r,2n^2) - H(n,3n^2/2).

The pairwise split and its sum are splitPair and triangles. This counts kernel contributions and supplies no matching credit. leading verifies the unequal edge coefficient inequality. recombine transfers a supplied pointwise polynomial error to the signed finite sum. incompatible proves the exponential scale contradiction. zeroFree proves the final implication for normalized sequences under explicit spectralInput, reconstruction error and power saving hypotheses.

The analytic implication from arbitrarily high near-line zeros to large normalized witnesses (spectralInput) is **unproved in Lean**. The contour estimates, grouped profile limit, application to the actual Mobius sum, and polynomial approximation still require formal proofs. The saving is a premise of the necessary-condition theorem, never its conclusion.
