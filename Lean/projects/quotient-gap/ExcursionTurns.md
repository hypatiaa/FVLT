# Opposite signs on both sides of a large excursion

**Hand proof for review.** This is a cancellation result across cutoffs for the full ordered sum. It does not assert that large excursions occur or give a linear bound. The input is the hand contour argument in [StripResidues](StripResidues.md). No RH, GRH, principal window or original bound is assumed.

For integer n let W(n) sum μ(a)μ(d)(1 + 1{3n² < 2ad ≤ 4n²}) over all ordered pairs in (n,√3 n] coprime to six in both coordinates. Write w(n)=W(n)/n². At reference scale N put

    L = log N,    c = 1/48.0718,    B = c L B^(−2/3)(log B)^(−1/3), B>1,
    h = 5(2/3)^(3/5) = 3.920263…,
    a = smaller positive solution of a + 2a^(−2/3) = h, about 0.434633.

### Two conclusions

1. For any fixed 0 < r < h and all sufficiently large integer N, if |w(N)| ≥ exp(−rB), then there are integers n₋ < N < n₊ with

       |n± − N| ≤ C N exp(−aB),
       sign(W(n±)) = −sign(W(N)),    |W(n±)| ≥ c₁ |W(N)|.

   The constants C and c₁>0 are uniform, potentially very large and very small respectively. Equivalently, a one-sided interval of that length on which the opposite sign is absent forces the stronger upper bound at N. For r below the known full exponent this implication is eventually vacuous. Its relevant range is between about 2.971 and 3.920 in B units.

2. For every interval I in [N/2,2N] and every fixed ε>0,

       |Σ_{n in I} W(n)| ≪ε N³ exp(−(h−ε)B).

   This is a signed sum. Its normalization is the whole scale N³ even for short intervals. The same argument gives |Σ w(n)| ≪ε N exp(−(h−ε)B). On the U scale of StripResidues the signed mean threshold is about 0.42516, versus 0.32221 for the individual upper bound.

### Freeze the contours once

Use N to choose all contour edges, clusters and representative zeros in StripResidues. They work without change for every integer n in [N/2,2N]. Indeed, the prefix argument only changes the half-integer endpoints, now comparable to N through 2√3 N. The heights and disk estimates depend on N alone. Powers of n and N with bounded real exponents are comparable. The row-by-row measure replacement remains uniform, with total variation O(N L^C). In particular the discarded errors are uniform before taking any average. The cluster count is bounded independently of N by [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2), applied at the fixed multiple of the zero-free width specified in StripResidues.

Thus w(n) is a bounded number of double contour integrals plus Oε(exp(−(h−ε)B)). Each integrand has n-dependence only through n^z, z=s+t−2. Retained pairs have representative ordinates γ_i, γ_j of the same sign. Write ω=γ_i+γ_j and x_i=log|γ_i|/B. On each contour product

    |z−iω| ≪ 1,    −1 ≤ Re z ≤ 0,    |ω| ≤ exp(7B).

The remaining factor is R(s)R(t) times the symmetrized sloping-edge kernel H₀ and the usual contour differentials. Pairs with heights differing by a factor at least two may be absorbed into the error by the separation estimate in StripResidues. For comparable heights take x=max(x_i,x_j), so log |ω|=xB+O(1). The integrated absolute cost including N^z is at most

    exp(−[x+2x^(−2/3)−o(1)]B).                                (1)

Indeed the kernel costs one inverse height, the two real parts supply the zero-free exponents by [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3), and all contour lengths and reciprocal losses cost at most powers of L. This uses no simplicity of zeros. Since x+2x^(−2/3) decreases until (4/3)^(3/5), all x≤a already fit the error. Keep only the other pairs. Their count M is bounded by an absolute M₀, and |ω| ≥ exp(aB).

### Positive averaging without an unknown sign choice

Choose either direction σ=+1 or −1 and use it for every shift. For each retained pair set u_j=π/|ω_j|. Take equal mass on all 2^M subset choices of the log displacement σ Σ u_j. For an exponential n^z at the unrounded arguments the multiplier is exactly

    ∏_j (1+exp(σ z u_j))/2.

On the contour product for pair i, exp(σ iω_i u_i)=−1. Thus its own factor has modulus O(1/|ω_i|), uniformly over the contours. The remaining factors have product bounded by exp(Σ u_j)=1+o(1), including for the backward direction. Multiplying (1) by that extra saving gives exponent at least

    min_{x>0} (2x + 2x^(−2/3)) = h.

This uses one half-turn per pair. It is important that the selected shifts depend on the contours alone.

Round each final argument N exp(σ Σ u_j) once to its nearest integer. Its log changes by O(1/N). On each exponential the error is O(exp(7B)/N) in absolute value, and integrating costs at most a power of L. This is negligible because B=o(L). We evaluate the uniform contour formula at those integers only. The displacement is O(M₀ N exp(−aB)), within the frozen range for large N. Every nonempty subset moves strictly off N because the shifts have one direction and the smallest step times N tends to infinity. Merge coincident rounded arguments by adding their weights.

The resulting convex average of w is Oε(exp(−(h−ε)B)). The original point has weight 2^(−M) ≥ 2^(−M₀). Choose ε=(h−r)/2. Under the excursion hypothesis the error is eventually less than half that weight times |w(N)|. With no other point the hypothesis is then impossible. Otherwise at least one other point has opposite sign and normalized magnitude ≥ 2^(−M₀−1)|w(N)|. Since n/N≥1/2 we may take c₁=2^(−M₀−3). Repeat in the opposite direction.

### Ordinary interval sums

No zero-dependent choice of sample points is required here. For w use p=0 and for W use p=2. For a retained contour pair,

    |Σ_{n in I} n^(p+z)| ≪ N^(p+Re z) [N/|ω| + 1+|ω|].

Integrate the power explicitly and bound the sum-minus-integral error by endpoint size and the integral of the absolute first derivative. The second term is negligible compared with the first since exp(14B)=o(N). After normalization we again gain 1/|ω|, so (1) yields h. Sum the uniform discarded errors directly. This proves both signed estimates.

### Limits

Each W uses its original ordered pairs. The averaging coefficients sum to one, and the argument never turns observations at different cutoffs into additional matching capacity. It does not construct disjoint arithmetic matches between cutoffs. The opposite-sign conclusion is conditional on a large value of the actual sum, with no example of such an asymptotic excursion claimed. N² exp(−rB) remains much larger than N. Uniform square-root cancellation stays open.
