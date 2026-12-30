# A zero-density argument for a wider range of stable modes

**Hand argument, subject to analytic review.** For each fixed 0 < a < 13/15, take K = floor(n^a) and L = log n. Use [the physical lattice](SharpPhase.md) with

    f(x) = μ(x) 1[(x,6)=1] 1[n<x≤√3 n],
    t_x = (4 log(x/n) − log 3)/(6 log(16/9)),
    F_k = Σ_x f(x) exp(2πi k t_x).

The energy estimate proposed here is

    Σ_{1≤k≤K} |F_k|² ≪_{a,A} n² L^(−A)    for each fixed A > 0.     (1)

As in [LowRefresh](LowRefresh.md), remove any collection of the endpoint-disjoint refresh pairs, writing g = f−p and G_k = F_k−P_k. It follows that

    Σ_{1≤k≤K} |G_k²−F_k²|/k ≪_{a,A} n L^(−A).                       (2)

No estimate on W, principal window, RH or GRH is assumed. The improvement from 2/3 concerns the exponent of the frequency cutoff for the **change** of the signed squares. Equation (1) alone gives only an n²-scale bound with logarithmic savings on a fixed low mode.

## Why a new input is needed

Modulating the short-interval proof by x^(icm), c = 4π/(3 log(16/9)), centers it at any prescribed harmonic m of polynomial size by [Theorem 3.1(i) of Matomäki et al.](https://arxiv.org/pdf/2411.05770#page=26). The same fixed interval length covers the clipped logarithmic intervals by the maximal progression convention. The exceptional starts can depend on m. Even after integrating them out in each block, adding a polynomial number of these bounds loses the logarithmic savings. Instead we count how many individual twists have a nearby zeta zero far to the right.

## A narrow smoothing with a collective edge allowance

Choose B > A+3 fixed, δ = L^(−B), r = ceil(L), Y = L^(B+4). Convolve the indicator of (0, log(√3)] on the real line with r copies of the uniform probability density on [−δ/(2r),δ/(2r)]. Call the result h. In the unrestricted sum with coefficients μ(x) 1[(x,6)=1] x^(ick) use weight h(log(x/n)). The original F_k differs from the sharp version of this sum only by a unit phase.

At most O(nδ+1) edge coefficients change, by at most one in modulus. Their phases still span less than 3/4 for large n and are separated on the unit circle by more than 1/(2n), by the derivative of t_x. Smear those coefficients over disjoint circular arcs of width 1/(4n). Parseval gives energy O(n(nδ+1)), and the sinc multiplier is bounded below by 1/2 for k ≤ K. This also bounds the sharp edge energy up to a constant. This argument avoids paying the pointwise endpoint error K times.

## Local Mellin contours

Write H(s) = ∫ h(v) exp(sv) dv. For 1/2 ≤ Re s ≤ 2 it is bounded, and

    |H(s)| ≪ min(1, (C r/(δ |s|))^r).

Indeed each box transform is bounded by exp(δ/r) and by C r/(δ |s|). The smoothed twist equals the integral divided by 2πi on Re s = 1+1/L of

    n^s H(s) / [ζ(s−ick) (1−2^(−s+ick)) (1−3^(−s+ick))].

Absolute convergence justifies inversion. Truncation at heights ±Y costs O(n^(−10)) for large n by the box bound and absolute convergence. Define

    d_k = min({49/100} ∪ {1−β : ζ(β+iγ)=0, 0<β<1, |γ+ck|≤Y+2}).

By the [Vinogradov–Korobov region, Bellotti](https://arxiv.org/pdf/2306.10680#page=1) and classical nonvanishing on Re s = 1 at bounded heights, d_k ≥ d₀ = c₀ L^(−2/3)(log L)^(−1/3) with c₀ sufficiently small. In particular d₀ L dominates log L. Fix 0 < u < 1/100 with a ≤ 13/15−4u. Shift to Re s = 1−(1−u)d_k.

Here is the needed uniform bound on the reciprocal in the rectangle. Put d = d_k. For each |v+ck| ≤ Y take a disk centered at 1+d+iv of radius (2−u/4)d. The function Z(w) = ζ(w)(w−1)/(w+1), defined by continuity at one, is analytic and nonzero throughout. Its logarithm has an analytic branch agreeing with the Euler logarithm plus the two elementary log terms on the right. On the inner disk of radius d/2 this branch is O(log L) by absolute convergence and d ≥ d₀.

On the outer disk log |Z| ≪ dL + log L. For |Im w| ≥ 3 this follows from [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) to the left of one, since d^(3/2) ≤ d. At and right of one use the elementary O(log(2+|Im w|)) bound by truncating the zeta series with its integral correction at height comparable to |Im w|. Bounded heights use compactness after pole removal. Borel–Carathéodory bounds the modulus of log Z on radius (2−u/2)d by O_u(dL+log L). Hadamard three circles applied to log Z between that radius and d/2 gives on radius (2−u)d

    |log Z| ≪_u (log L)^θ (dL + log L)^(1−θ) = o_u(dL)

with θ > 0 depending only on u. This controls the entire horizontal segment at height v, including the shifted line. The reciprocal of ζ is bounded by exp(o_u(dL)) there since |(w−1)/(w+1)| ≤ 1. The two Euler corrections are bounded because Re w ≥ 0.51.

There are no poles to cross. On the horizontal sides the decay of H gives O(n^(−10)) after integration. The new vertical integral costs O(n exp(−(1−u)dL + o_u(dL)) Y). Thus for sufficiently large n the squared smoothed sum divided by n² is at most

    exp(−2(1−2u)d_k L).                                              (3)

## Counting the bad heights

At d_k = 49/100 use the trivial count K. The exponent a − 2(1−2u)·49/100 is at most −1/10. For all smaller distances use bins [d,(1+u)d) downwards from 49/100 with a fixed geometric ratio. Stop at the first lower end at or below d₀. Every occupied bin has d ≥ d₀/(1+u). A contributing zero has β ≥ 1−(1+u)d and |γ| ≤ T = cK+Y+3. Each zero meets O(Y+1) sample heights by their fixed spacing.

For the finitely many bins bounded away from zero use [Guth and Maynard, equation (1.4)](https://arxiv.org/pdf/2405.20552#page=2), with density exponent 30/13 and an o(1) in the exponent of T. For all remaining bins use [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2), with exponent 57.8875 ((1+u)d)^(3/2) and a fixed log power. Choose the fixed dividing distance small enough that (1+u)d ≤ 0.02 and 57.8875 √((1+u)d) ≤ 30/13 on this latter range. This avoids applying an uncontrolled o(1) to shrinking distances. Since log T = aL+O(1), the count per bin is eventually at most

    exp(((30/13)a(1+u)+u)dL).

The extra u dL absorbs the polylogarithmic multiplicities and constants. Multiplication by (3) leaves at most exp(−2u dL), since

    (30/13)a(1+u) + 3u ≤ 2(1−2u).

There are O_u(log L) bins, so the total normalized smooth energy beats every fixed inverse power of L. Restoring the sharp edges proves (1). This uses zero counts and no lower bound on individual derivatives at zeros.

## Return to the signed instrument

By disjointness and anchor spacing, the cumulative p on the log circle is O(log n) and returns to zero. Parseval gives Σ |P_k/k|² ≪ L². Write A_K for the energy in (1) and B_K for this prefix energy restricted to 1 ≤ k ≤ K. The weighted perturbation is at most 2√(A_K B_K)+K B_K. Apply (1) with an arbitrarily large exponent to obtain (2). The same budget covers every subset of these frequencies and every translation. No endpoint is allocated again.

In the [sharp physical polynomial](SharpPhase.md), use F_k for k ≤ K and G_k above K. This costs o(n) beyond the sharp cutoff allowance. The constant 4M²/3, the original signed low modes and the remaining upper part must still be controlled together. The argument gives no endpoint a = 13/15 claim.

## Checks and limitations

The [script](density86_check.py) checks the integer cutoff K = floor(n^(5/6)), disjointness and the exact forms. It evaluates phases and energies numerically. From the [table](density86.csv) the n = 900 case has K = 289, peak prefix 2, absolute weighted change 595.8554 and signed window change +13.3045. At n = 10000, K = 2154, the respective readings are 3, 5456.3310 and +18.0726. The finite data do not establish any decay rate.

[Lean](DensityBand.lean) and the [Nucleus replay](DensityBand.log) check five finite or conditional inequalities for margins, counts times squared bounds, summation and the edge allowance. The analytic proof including the smoothing, contour shift, density estimates and Fourier application is a hand argument.
