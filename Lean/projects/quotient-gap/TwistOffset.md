# Can a Fourier phase hide a persistent correction?

[Lean](TwistOffset.lean) · [Nucleus replay](TwistOffset.log) · [Frequency checks](twist161.py) · [ShortOffset](ShortOffset.md) · [OffsetMean](OffsetMean.md)

## Hand estimate

Use e(x)=exp(2πix). On the squarefree sites coprime to six in (n,√3 n], the upper and lower integer cutoffs are floor(2n²/b) and floor(3n²/(2a)). At t write c(n,t) for the upper Möbius sign minus the lower sign, a missing sign counting as zero. As in RawCut, split the readings into shared and lone. Either part or their sum is permitted. Write F_n for the band-restricted Möbius prefix and

    E_H(n) = Σ_t c(n,t) [F_n(t) − F_n(t−(t mod H))].

For fixed A,ε>0, any positive integer H fixed on the window I in (N,2N], and Y=|I| ≥ N^(1/3+ε), the hand argument gives

    sup_α |Σ_{n∈I} e(αn) E_H(n)| ≪_{A,ε} HNY / log^A N.

This includes α=0 and arbitrary real linear twists. The cube root describes averaging length. The theorem does not give the absolute average, a pointwise bound, or an estimate on the coarse contribution. It uses no principal window, original bound, RH or GRH. Different modes measure the same endpoints.

## Proof

Reduce ε if necessary to less than 1/12. Divide long intervals into pieces of length comparable to N^(2/3) if Y>N^(2/3). Below take Y≤N^(2/3). Put L=log N. As in OffsetMean, for each offset i<H the constraint n<t−i≤√3 n gives an interval J_t inside I. The complex transfer lemma reduces matters to

    Σ_t |Σ_{n∈J_t} c(n,t)e(α_t n)| ≪ NY/L^A                       (1)

for arbitrary J_t and even arbitrary α_t in [−1/2,1/2]. This also allows modes chosen separately for each raw address. Treat each whole boundary and the shared form, then subtract.

**Windows.** Use the [ShortOffset geometry](ShortOffset.md). For fixed t comparable to N the single site k or the affine family index k is restricted to O(Y) consecutive positions around the appropriate inverse center. The possible n are in a half-open root interval [u,v) of bounded length with endpoints √(P(k)(t+s)), s=0,1, P affine positive of fixed slope and size comparable to N. The shared formula uses P=max(4a,3b)/6 on the left and min(4a,3b)/6 on the right with (a,b)=(18k+u₀,24k+v₀) from ContactMean. For a single site P=2k/T with T=3 or 4.

Enforce J_t by integer half-open endpoints and the band by [a/√3,a), similarly for b. Discard partially clipped windows at cost O(N). Indeed for each fixed t an endpoint of J_t belongs to O(1) root intervals by the reciprocal formula, and for each fixed k a band endpoint meets O(1) values of t. Empty intersections contribute nothing. Fully contained nonempty windows are a bounded union of k intervals for each t by squaring the endpoint comparisons. On each piece the length v−u has bounded variation since it is bounded and its derivative changes sign at most once.

**Rounding.** Set ρ=L^(−A−3). Smooth the indicator of [u,v) by convolution with a nonnegative smooth unit-mass bump supported in [−ρ,ρ]. At integer n the change is supported within ρ of a root. Count these errors before imposing any arithmetic sign restrictions. For each integer n in I enlarged by two and either endpoint, such proximity forces

    |n²/P(k) − (t+s)| ≤ 6ρ

by difference of squares (here n+x≤6P(k) for a nearby root x, since the original sites exceed the window's n up to a bounded displacement). The integer target is unique for large N. For a fixed n the function n²/P(k) has second derivative comparable to 1/N on the relevant fixed proportional range. The ordinary Erdős–Turán inequality through floor(N^(1/3)) modes and the second derivative bound O(√(hN)+√(N/h)) give O(ρN+N^(2/3)) near hits. Summing over n costs O(NY/L^A). This step is global across t. It does not require equidistribution on a single short k interval.

**Poisson expansion.** For fixed t, apply Poisson summation to the smoothed indicator times e(α_t x). Each mode has the form

    bump_hat(ρ(h−α_t)) e((α_t−h)u) ∫₀^(v−u) e((α_t−h)y) dy.

For |h|>J=ceil(L^(2A+8)) the absolute tail is O(L^(−A−2)) per pair by rapid decay and the integral bound O(1/|h|). There are O(NY) pairs. The integral is bounded with bounded variation in k uniformly in h because its derivative in the length has modulus one. Use partial summation. Taylor expansion of u in k about the center of its interval through degree four has error O(N(Y/N)^5)=O(N^(−2/3)). Even after multiplication by O(J) and summing O(J) modes this error is negligible. The resulting phase is polynomial of degree at most four in either affine site coordinate. This removes any need for a lower bound on |α_t−h|.

**Arithmetic input.** Use [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 1.1(i) and (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3), with the circle filtered to degree four and its fixed character e(x). This gives polynomial phase control simultaneously over subprogressions. The polynomial specialization is discussed on [page 4](https://arxiv.org/pdf/2411.05770v2#page=4). The maximal progression version matters here.

As in ShortOffset use intervals of length CY covering each site range with room for a unit shift in the start. The centers are T X²/(2t), X the left end of I, and have bounded overlap for unit shifts. Use finitely many dyadic ranges for starts and a smaller positive exponent than ε. For every D there are O_D(N/L^D) exceptional t, costing O_D(NY/L^D) by counting before smoothing. At every other center the polynomial Möbius sums on all needed subprogressions are O_D(Y/L^D). Single boundaries need just the unit classes modulo six. For the shared coefficient μ(b)μ²(a)−μ(a)μ²(b) expand the squarefree companion up to d≤L^(A+3) after smoothing. The large-d terms in the smoothed count cost O(Y(N/L^(A+3)+√N)) since each site occurs at O(Y) cutoffs. To avoid any extra divisor factor in the rounding estimate, smooth with the original bounded coefficients first, then truncate the companion in the full smoothed sum, whose absolute weight per pair is bounded. Every retained divisibility condition cuts out a progression in the other coordinate. Taking D>5A+30 absorbs both the sieve length and the modes. This proves (1).

## Frequency checks

At H=24 and 4096<n≤8192 the combined zero-frequency sum is 2276. For each q the script folds by n mod q, checks exact parent-child totals, then checks Parseval numerically. Magnitudes below are unnormalized floating readings, including the zero mode in the search.

    q     maximizing k/q     magnitude
    6         1/6             6374.091
    12        1/12            8458.428
    24        2/24            8458.428
    48        1/48           15825.585
    96        2/96           15825.585
    192       9/192          24639.508

The last frequency has reduced denominator 64. The grid maximum can rise simply because new frequencies become available. No finite observation demonstrates the asymptotic estimate.

Nucleus Lean and leanchecker verified five finite lemmas on rounding, uniqueness, complex offset transfer and projection. The analytic argument and Python tests are separate. A general choice of sign for each n is outside the linear-phase conclusion. The coarse form and the uniform arithmetic bound remain open.
