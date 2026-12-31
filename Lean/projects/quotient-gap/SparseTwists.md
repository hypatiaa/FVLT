# A separate contour height for each physical harmonic

**Hand proof for review.** This improves the constant in [TwoTwists](TwoTwists.md) for the undeleted Möbius band by using a zero count in addition to the zero-free region. No new Lean result or priority claim. The linear bound remains open.

Write L = log n and U = L^(3/5) (log L)^(−1/5). For each fixed positive b below

    2 ((5/3)^(1/3) / 57.54)^(3/5) = 0.1947232596…,

we obtain |W| ≪_b n² exp(−b U), uniformly also for translations of the physical strip and their normalized averages. The previous common-height threshold was 0.147572635… . These constants refer to the specified proofs. No RH, GRH, principal-window estimate or original form bound is used.

## What to sum

Use the full f(a) = μ(a) on n < a ≤ √3 n, (a,6)=1 and zero elsewhere. Let

    t(a) = log(a⁴/(3n⁴)) / (6 log(16/9)),
    G(k) = Σ f(a) exp(2π i k t(a)),    τ_k = 4π k/(3 log(16/9)).

At zero translation W sums f(a)f(d) times 1 + the indicator of 3n² < 2ad ≤ 4n². For translations use the periodic strip of radius 1/6 with half endpoints. By the sharp truncation argument in [TwoTwists](TwoTwists.md), it suffices to bound

    |G(0)|² + Σ_{1≤k≤K} |G(k)|²/k

plus O(n+n² log(2K)/K). All shifts have unit phase factors. No matching is used. Every pair occurs once in the ordered form and the frequencies do not create additional endpoint capacity.

Fix c < 1/57.54 positive, so close to this threshold that b < 2 (c (5/3)^(1/3))^(3/5). Define B>1 for large n by

    B = c L B^(−2/3) (log B)^(−1/3).

Then B/U tends to (c (5/3)^(1/3))^(3/5). Take K = floor(exp(2B)). Choose a fixed ρ>0 with (1+ρ)c < 1/57.54.

## Local test at level t

For any fixed 1/2 ≤ t ≤ 1 put Y = exp(tB), d = tB/L. A nonnegative k ≤ K passes if no nontrivial zeta zero β+iγ satisfies both

    β ≥ 1 − (1+ρ)d,    |γ+τ_k| ≤ Y+2.

Passing implies |G(k)| ≪ n L^C exp(−tB). Here and below constants may depend on the fixed margins.

To see this, apply sharp truncated Perron to μ(a)1_{(a,6)=1} a^(iτ_k) at height Y on Re w = 1+1/L. The two half-integer cutoffs and the series are exactly as in [TwoTwists](TwoTwists.md). Absolute truncation error is O(nL/Y) independently of the modulation. Shift to Re w = 1−d.

For each ordinate v of w−iτ_k, take the disk centered at 1+d+iv of radius (2+ρ/2)d. It lies within the tested heights and right of the forbidden line. Use the analytic nonvanishing function Z(s) = ζ(s)(s−1)/(s+1) with its removable value at one. By [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1), log |Z| ≪ log L on the left part since d^(3/2) B = O(1). Indeed B^(5/2)/L^(3/2) = c^(3/2)/√log B. The right part follows by elementary Euler summation and bounded heights by compactness. At the center an Euler-series logarithm of ζ plus a logarithm of the rational factor has modulus O(log L). Borel–Carathéodory to radius 2d thus bounds 1/Z by a power of L. The same holds for 1/ζ and the two Euler corrections are bounded. The horizontal edges cost O(n L^C/Y), and the shifted vertical integral costs O(n L^C exp(−dL)), absorbing log Y. This proves the passing estimate including k=0.

## Cost of a failed test

Two separate facts give the gain.

1. **Few failures.** [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2) counts zeros at real part at least 1−(1+ρ)d up to height 20K by a fixed power of L. Indeed the real part threshold eventually exceeds 0.98 and the exponential factor has logarithm O(d^(3/2) log K) = O(1). Reflect to negative heights. Each zero affects O(Y+1) harmonics by their constant spacing. Hence at most L^C exp(tB) harmonics fail.
2. **Failures are expensive in frequency.** Every failed k is at least exp(t^(−3/2) B) for sufficiently large n. Otherwise |γ| ≤ 20 exp(t^(−3/2) B), since t ≤ 1. At this height [Ford, application (i)](https://arxiv.org/pdf/1910.08209#page=2) gives zero-free width at least (1+o(1)) tB/(57.54 c L), strictly larger than (1+ρ)d. Bounded heights follow by classical nonvanishing on the one-line. In particular zero passes every level and all frequencies through K pass at t=1/2.

Use a finite grid from 1/2 to 1 of spacing h=1/(2m), m a fixed positive integer. Frequencies passing at 1 cost O(n² L^C exp(−2B)) in total by harmonic summation, including the constant mode separately. Assign every other frequency to its first failed level t in ascending order. The preceding pass bounds its square. The count and minimum frequency bound its class contribution by

    n² L^C exp([t − t^(−3/2) − 2(t−h)] B)
      ≤ n² L^C exp(−(2−2h) B),

because t + t^(−3/2) decreases to 2 on this interval. The constants are uniform over the finite grid. Pick m large enough that (2−2h) lim(B/U) > b. This absorbs the logarithms as well as the sharp truncation error and proves the claim.

## Limit of this argument

The zero count from [DensityBand](DensityBand.md) is used here at a shorter frequency range with a different local height at each test. The estimate still takes absolute values across harmonics. Even the zero term in this positive majorant would require |Σ f| ≪ √n to reach O(n). That separate demand need not follow from signed cancellation in W. The estimate remains n^(2−o(1)) and says nothing about arbitrary survivor masks.
