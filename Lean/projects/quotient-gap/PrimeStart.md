# Selected physical tails starting below the square root

**Hand proof for review.** The full Möbius input admits a sublinear total absolute tail for almost every prime starting grid in a short multiplicative range just below √n. Selection differs from [SelectedTail](SelectedTail.md): this result starts earlier but gives a weaker saving and does not start on a prescribed grid. No new Lean check, priority claim or bound for the entire form at linear scale.

## Statement

Put L = log n, λ = (L/log L)^(1/3), P = √n exp(−0.02λ). Use f(a)=μ(a) on n < a ≤ √3 n coprime to six and zero elsewhere. Let

    t(a) = log(a⁴/(3n⁴))/(6 log(16/9)),    G(k) = Σ f(a) exp(2π i k t(a)).
    W(s) = Σ f(a)f(d) [1+H(t(a)+t(d)+s)],
    F(q,s) = q⁻¹ Σ_{0≤r<q} W(s+r/q),
    V(q) = Σ_{j≥0} sup_s |F(q·2^j,s) − F(q·2^(j+1),s)|.

H on the unit circle tests distance below 1/6 from zero with half weight at equality. Thus W(0) uses the original ordered product kernel 1+1{3n²<2ad≤4n²}.

    Average of V(p) over primes P ≤ p ≤ 2P ≪ n exp(−0.009λ).

In particular outside a proportion O(exp(−0.004λ)) of those primes, V(p) ≤ n exp(−0.005λ). These are asymptotic estimates with no practical onset asserted. All primes considered are eventually coprime to six. No RH, GRH, principal window or original bound is used.

## Arithmetic input at polynomial height

For X = floor(n^0.55) we claim

    Σ_{1≤k≤X} |G(k)|² ≪ n² exp(−0.05λ).                       (1)

Combine the unit contour intervals from [LocalDetours](LocalDetours.md) with the three-circles estimate in [DensityBand](DensityBand.md). The key order of summation is to fix the vertical interval *before* counting bad frequencies.

Up to a unit factor each twist is a^(iαk), α=4π/(3 log(16/9)). For the two half-integer prefix cutoffs use Perron at height X on Re w=1+1/L. The series with s=w−iαk is 1/[ζ(s)(1−2^(−s))(1−3^(−s))]. Absolute truncation costs O(n L/X) per frequency as in [TwoTwists](TwoTwists.md). For −X ≤ j < X integral define d=d(k,j) as the smaller of 0.4 and the least 1−β of a nontrivial zeta zero β+iγ with dist(γ+αk,[j,j+1]) ≤ 2, taking the cap if none exists.

Uniformly d ≥ d₀ = 0.03λ/L eventually: [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3) through 20X has limiting constant 0.55^(−2/3)/48.0718 > 0.03098, and bounded heights use classical nonvanishing at real part one.

Move the j-th unit segment to real part 1−0.98d. At each ordinate v of s in that slab take the disk centered at 1+d+iv of radius 1.995d. It lies in the zero-free region defined by d and avoids the pole of the regularized function Z(s)=ζ(s)(s−1)/(s+1), with the singularity at one removed. On radius d/2 the logarithm of Z normalized by the Euler series has modulus O(log L). On the outer disk its real part is O(dL+log L) from above by [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) on the left and elementary Euler summation on the right, using compactness at bounded heights. Borel–Carathéodory at radius 1.99d followed by Hadamard three circles for log Z at radius 1.98d gives

    |log Z| ≪ (log L)^θ (dL+log L)^(1−θ) = o(dL)

for an absolute θ>0, since λ/log L tends to infinity. This covers the shifted rectangle including its horizontal joins. The Euler corrections stay bounded. Adjacent horizontal integrals cancel on their common portions. Charge each residual segment to the shallower adjacent slab. For all large n the corresponding vertical and at most two joins cost O(n exp(−0.96dL)/(1+|j|)). At the two exterior ends use the worst reciprocal bound exp(o(L)) and denominator X. Hence

    |G(k)|/n ≪ n^(−0.55+o(1)) + Σ_j exp(−0.96 d(k,j)L)/(1+|j|).

For fixed j, each zero can affect O(1) distinct k because α is fixed and the tested interval has length five. At the cap the sum over k of exp(−1.92 d(k,j)L) costs at most X n^(−0.768). For distances below 10^(−5) bin geometrically from d₀ with ratio 1.02. In a bin starting at u, [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2) bounds the count by

    ≪ L^C exp(57.8875 (1.02u)^(3/2) log(20X)) ≤ exp(0.12 u L)

eventually, since 57.8875 · 1.02^(3/2) · √(10^(−5)) · 0.55 < 0.104 and uL ≥ 0.03λ. For 10^(−5) ≤ d < 0.4 use a separate finite set of fixed bins with the same ratio. [Guth–Maynard, (1.4)](https://arxiv.org/pdf/2405.20552#page=2) gives a count at most exp(1.31 u L) eventually, since (30/13) · 1.02 · 0.55 < 1.295. This use of the o(1) exponent is only at fixed distances.

The small bins therefore cost O(log L · exp(−0.054λ)) in total and the fixed bins save a fixed power. Cauchy–Schwarz with weights 1/(1+|j|), followed by summation over k, costs at most two factors O(L). The squared exterior and truncation errors summed over k are n^(−0.55+o(1)) after normalization. This proves (1).

## From energy to actual sharp folds

Let K=floor(n^1.1). The sharp approximation in [SelectedTail](SelectedTail.md) applies also for q≥P. Its bound before substituting q is

    O((log K)/K · (n² + K²/q + n² log K/q)) = O(n^0.9 log² n).

The proof bounds unsigned jump errors for all integer pairs by the Fejér kernel and the unweighted second derivative test, uniformly in the translation. The displayed order follows because K²/P=n^(1.7+o(1)). Subtracting adjacent folded polynomials keeps only k/p integral with exact two-adic valuation j. Each k therefore contributes at most once to V(p), with the original squared coefficient G(k)² and its signed strip factor. Above K the discrepancy of an interval on a q-grid is O(1/q) and the geometric tail costs O(n²/K). Consequently

    V(p) ≪ n^0.9 L³ + Σ_{1≤k≤K, p|k} |G(k)|²/k.

There are ≫ P/L candidate primes by the prime number theorem. Since P²>X and P³>K eventually, each k≤X occurs for at most one candidate, each k≤K for at most two. The average contribution through X is by (1)

    ≪ L n² exp(−0.05λ)/P² = L n exp(−0.01λ).

For y≥1, Σ_{1≤k≤y}|G(k)|² ≪ n(n+y): spread each weight over an arc of length 1/(4(n+y)) at its physical phase, preserving its mass. Arcs are disjoint by [SharpPhase](SharpPhase.md) and each sinc multiplier through y is bounded away from zero. Apply Parseval. Summing doubled blocks from X to K with weight 1/k gives O(n²/X+nL). Thus the remaining prime average is O((L/P)(n²/X+nL)) = n^(0.95+o(1)). The asserted mean follows by absorbing L, and the proportion bound follows by Markov.

## What the choice leaves unpaid

Averaging is a way to choose one grid. The different grids never supply independent matching capacity. There are no endpoint deletions. For any selected p, F(p,s) differs from 4(Σ f)²/3 by at most V(p), by telescoping to the circle mean. Still,

    W(s) = [W(s)−F(p,s)] + 4(Σ f)²/3 + O(V(p)).

The bracket includes the harmonics not divisible by p. It could compensate the constant or reinforce it. The estimate neither controls that combination nor implies a bound for a specific dyadic starting grid. It is a sublinear estimate for the selected tail only.
