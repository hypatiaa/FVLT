# How many deep physical digits can carry a resonance?

**Hand proof for review.** On the full physical Möbius band, all but a bounded number of sufficiently deep dyadic differences together satisfy a stronger absolute bound. The exceptional frequencies stay in the accounting. No new Lean theorem, claim of priority, or linear estimate.

## Definitions and results

Use [LocalDetours](LocalDetours.md) with f(a) = μ(a) on n < a ≤ √3 n coprime to six and zero elsewhere. Put L = log n, U = L^(3/5)(log L)^(−1/5),

    c = 1/48.0718,    B = c L B^(−2/3)(log B)^(−1/3),    B > 1,
    A = (c (5/3)^(1/3))^(3/5),    m = (5/2)(4/3)^(3/5).

Then B ∼ A U. Let t(a) = log(a⁴/(3n⁴))/(6 log(16/9)), G(k) = Σ f(a) exp(2π i k t(a)), α = 4π/(3 log(16/9)). The periodic mask H is one at distance below 1/6 from an integer, half at equality, zero elsewhere. Write W(s) for the ordered sum with kernel 1+H(t(a)+t(d)+s). At s=0 this uses the strip 3n² < 2ad ≤ 4n². Let

    F_j(s) = 2^(−j) Σ_{0≤r<2^j} W(s+r/2^j),
    Δ_j(s) = F_j(s) − F_{j+1}(s),    J = ceil(B/log 2).

For any fixed ε>0, uniformly as n grows,

    sup_s |W(s)| ≪ε n² exp(−(m−ε) B).
    Σ_{j≥J, j outside E_n} sup_s |Δ_j(s)| ≪ε n² exp(−(4−ε) B),

where E_n has bounded cardinality independent of n, s and ε. The two thresholds on the U scale are mA ≈ 0.32221 and 4A ≈ 0.43381. No claim about practical numerical sizes of the constants. The first improvement uses a stronger published zero-free region. The second uses the spacing of multiples and a bounded zero count.

These are [physical differences](PhysicalFold.md), not arbitrary rank permutations. On an exact N-tick representation with N a power of two times three and enough dyadic resolution, depth j reads conductor N/2^j because nonconstant multiples of three vanish. Averages over 3·2^j equally spaced translations would themselves kill every nonconstant term. No deeper-rank identification is assumed for a fixed compressed clock.

## Two analytic inputs

Set K = floor(exp(4B)), T = 20K, D = 2B/L. Use [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3) for the asymptotic zero-free width with constant c. Form the multiset Z of zeros β+iγ of ζ with |γ| ≤ T and 1−β ≤ 2D. It has O(1) members. Indeed

    2D (log T)^(2/3) (log log T)^(1/3) → 4 · 4^(2/3) c.

Take any fixed larger admissible constant, for instance 1, in [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2), then reflect. This is an asymptotic count and does not locate or guarantee any zeros. The wider fixed strip makes Z independent of the margin used below.

Take 0 < ρ < 1 fixed. The unit-slab contour proof of [LocalDetours](LocalDetours.md) uses only the zeros through width (1+ρ)D, a subset of Z. Enlarging that sum of nonnegative terms gives, for 0 ≤ k ≤ K,

    |G(k)|/n ≪ρ L^C [exp(−2B) +
       Σ_Z exp(−L(1−β)/(1+ρ))/(1+|γ+αk|)].

The factor L^C may depend on ρ. The disk argument needs widths comparable to B/L, which follow from the asymptotic zero-free region through T and compact-height nonvanishing. For R = |γ|, x = log R / B, every member of Z eventually has 0.05 ≤ x ≤ 4.1. At exp(0.05B) the zero-free width exceeds 4B/L. Consequently

    L(1−β) ≥ (1−o(1)) B x^(−2/3)

uniformly on this compact range. Square by Cauchy over 1+|Z| terms. The weighted sum of (1+|γ+αk|)^(−2) with weights 1/(1+k) is O(1/R), by splitting at R/(2α) as in LocalDetours. Thus each zero costs at most a polynomial in L times exp(−[x+2x^(−2/3)/(1+ρ)−o(1)]B) in the normalized weighted energy. Minimize first at ρ=0 and choose ρ sufficiently small for the requested ε. The minimum is m at x*=(4/3)^(3/5). The [sharp truncation](TwoTwists.md) costs O(n+n² log(2K)/K). This proves the first bound.

**Inverse consequence.** Along any sequence with |W(s)|/n² ≥ exp(−(m+o(1))B), some zero in Z must have log |γ| / B → x* and L(1−β)/B → (x*)^(−2/3). Indeed minimize x+2L(1−β)/B over Z. If its minimum exceeded m by a fixed amount on a subsequence, choosing a sufficiently small fixed ρ there would contradict the assumed size. The empty set is excluded by the cap and truncation errors. Compactness and the unique minimum give both limits. This is a necessary condition only.

## One exceptional frequency per zero

Put Q = 2^J. From the positive multiples of Q through K, choose for each zero a k minimizing |γ+αk|, breaking ties toward the smaller k. Let P be the union of those choices and E_n the set of their 2-adic valuations. Both sizes are bounded by |Z|. Keeping an inactive multiple of three on this list is harmless.

On the remaining positive multiples of Q we have

    Σ 1/[k(1+|γ+αk|)²] ≪ log(2K)/(Q R²) + 1/(R Q²).

For k ≤ R/(2α), sum 1/k on the multiples and use distance ≥ R/2. Above this split, 1/k ≤ 2α/R. After omitting a nearest point on the entire progression, the other distances are at least αQ/2 with at most a bounded number per interval of length αQ. Their inverse squares sum to O(Q^(−2)), including ties and resonances beyond either endpoint.

Since Q ≥ exp(B), at ρ=0 the two normalized exponents after squaring are at least

    1 + min_{x>0} (2x + 2x^(−2/3)) = 1 + 5(2/3)^(3/5) > 4,
    2 + min_{x>0} (x + 2x^(−2/3)) = 2 + m > 4.

Both strict gaps persist for small fixed ρ. The cap term costs at most L^C exp(−4B). Therefore the sum of |G(k)|²/k on these remaining multiples is ≪ε n² exp(−(4−ε)B).

## Return to the actual differences

The Fourier polynomial for W(s) through K assigns each positive harmonic k to precisely the difference j = v₂(k), with coefficient

    (2/π) sin(πk/3) Re(exp(2π i k s) G(k)²)/k.

For j ≥ J outside E_n all these frequencies are remaining multiples of Q. Sum their absolute bounds once. Through floor(log₂ K) the sharp truncation errors cost O(log(2K)(n+n² log(2K)/K)) in total. Above that depth the average of each translated interval indicator differs from 1/3 by O(2^(−j)) by counting grid points, including half endpoints. Thus the infinite tail costs O(n²/K). This proves the second assertion. Even in the exceptional digits only the frequencies in P need separate treatment if the displayed harmonic terms are subtracted first.

The endpoint labels never change. The decomposition spends no matching capacity and adds no independent copies of the original sites. Shallow digits, the exceptional terms and the constant square remain in W. All estimates are n^(2−o(1)), with no use of the desired bound, principal window, RH or GRH.
