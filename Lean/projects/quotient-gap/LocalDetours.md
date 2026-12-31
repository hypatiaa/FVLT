# Short detours around exceptional zeros

**Hand proof for review.** With the same zero-free and zero-density inputs as [SparseTwists](SparseTwists.md), a contour that changes its real part along the path gives a larger exponential constant. This is a bound for the undeleted physical band. No priority claim, Lean certification or uniform linear estimate.

Put L = log n and U = L^(3/5) (log L)^(−1/5). Define

    A = ((5/3)^(1/3) / 57.54)^(3/5),
    m = min_{x>0} (x + 2 x^(−2/3)) = (5/2)(4/3)^(3/5).

For every fixed positive b below m A = 0.289261801… we obtain

    |W| ≪_b n² exp(−b U).

The previous threshold was 2A. No original estimate, principal window, RH or GRH is assumed.

## Reduction to one weighted norm

Let f(a) = μ(a) on n < a ≤ √3 n with gcd(a,6)=1, zero elsewhere. The ordered sum uses f(a)f(d) times 1 + the indicator of 3n² < 2ad ≤ 4n². Use physical phases and twists

    t(a) = log(a⁴/(3n⁴))/(6 log(16/9)),
    G(k) = Σ f(a) exp(2π i k t(a)),    τ_k = α k,    α = 4π/(3 log(16/9)).

By [TwoTwists](TwoTwists.md), for 2 ≤ K ≤ n the absolute value is bounded by a constant times

    Σ_{k=0}^K |G(k)|²/(1+k) + n + n² log(2K)/K.

This holds also after any common strip translation with half weight at jumps and hence for every normalized fold, including 3·2^j. The physical sum includes both orders and the diagonal. There is no matching, deletion or second allocation of endpoints.

Choose fixed c < 1/57.54 positive with b < m (c (5/3)^(1/3))^(3/5). Take B>1 solving B = c L B^(−2/3) (log B)^(−1/3). Then B/U tends to (c (5/3)^(1/3))^(3/5). Put K = floor(exp(4B)), D = 2B/L, and choose ρ>0 with (1+ρ)c < 1/57.54.

## A contour made of unit intervals

Use the two half-integer Perron cutoffs of [TwoTwists](TwoTwists.md) with height K and initial line 1+1/L. Apart from a constant phase the series at w is

    1 / [ζ(s)(1−2^(−s))(1−3^(−s))],    s = w−iτ_k.

The error of truncation is O(nL/K) per prefix, uniformly in k. Let Z be the multiset of nontrivial zeros β+iγ with |γ| ≤ 20K and 1−β ≤ (1+ρ)D. By [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2) and reflection, its size is at most L^C for some fixed C. Indeed D tends to zero and D^(3/2) log(20K) is bounded. No simplicity or separation of zeros is needed.

For each integer j from −K through K−1, on j ≤ Im w ≤ j+1 move to Re w = 1−d_j, where

    d_j = min( {D} ∪ {(1−β)/(1+ρ) : β+iγ in Z,
                          dist(γ+τ_k,[j,j+1]) ≤ 2} ).

All widths are bounded below by a fixed positive multiple of B/L by [Ford, application (i)](https://arxiv.org/pdf/1910.08209#page=2) and nonvanishing on the one-line at bounded heights. The rectangles contain no poles of the integrand. The pole of ζ gives a removable zero of its reciprocal.

Here are details of uniformity. At every ordinate v = Im w − τ_k in a slab, take the disk centered at 1+d_j+iv with radius (2+ρ/2)d_j. Its height lies within 20K as α < 8. A zero there would belong to Z and would violate the minimum defining d_j. The regularized zeta function ζ(s)(s−1)/(s+1) is nonvanishing and analytic on the disk. Its log modulus is bounded above by O(log L) by [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) on the left, elementary Euler summation on the right and compactness at bounded heights. The growth term is bounded since D^(3/2) B = O(1). At the center the Euler series and rational factor give a logarithm of size O(log L). Borel–Carathéodory on radius 2d_j therefore bounds the reciprocal by L^C throughout the rectangle, as in [SparseTwists](SparseTwists.md). The Euler corrections are bounded. In particular 1/L ≤ d_j for large n.

Sum the rectangle identities. At every internal join the two oppositely oriented horizontals cancel on their common part. Only the segment between the two shifted lines remains. Its length is at most D and its largest power of n is at the shallower of those lines. Charge it to that adjacent slab, at most two charges per slab. At the exterior ends the two horizontals cost O(n L^C/K). Thus each unit vertical and its assigned joins together cost at most

    n L^C exp(−L d_j)/(1+|j|).

This retains the Perron denominator even for detours. The cap D contributes O(n L^C exp(−2B)) after summing the harmonic series and increasing C. For a fixed zero there are at most six slabs within the specified distance and 1+|j| is comparable to 1+|γ+τ_k| on them. This proves

    |G(k)|/n ≪ L^C [exp(−2B) +
         Σ_{β+iγ in Z} exp(−L(1−β)/(1+ρ))/(1+|γ+α k|)].

## Charge the resonance only where it occurs

For R = |γ| ≥ 2,

    Σ_{k=0}^K 1/[(1+k)(1+|γ+α k|)²] ≪ 1/R.

For k ≤ R/(2α) the bound is O(log(2+R)/R²), including k=0. Above this split use 1/(1+k) ≤ 2α/R and sum the inverse squares on a fixed-spacing progression. This includes exact resonance with no small-divisor loss.

For every zero in Z, x = log R / B lies in [1/10, 41/10] eventually. The upper bound is immediate. At heights through exp(B/10) the Ford width exceeds (1+ρ)D for large n. Uniformly in this compact x range, the same zero-free region gives

    L(1−β)/(1+ρ) ≥ x^(−2/3) B

for large n, using the strict margin in c and log(xB)/log B → 1. Square the detour bound by Cauchy–Schwarz over at most 1+|Z| terms, then sum over k with weight 1/(1+k). Absorb all powers of L into L^C. The resulting bound after division by n² is

    ≪ L^C [exp(−4B) + Σ_{β+iγ in Z} exp(−(x+2x^(−2/3))B)]
    ≪ L^C exp(−m B).

Differentiation gives the minimum at x=(4/3)^(3/5). Since m < 4, the truncation error is affordable. The strict choice of c absorbs polynomial factors in L. This proves the claimed bound.

## What improved and what did not

The previous test shortened the entire contour when a zero was close. A local detour instead pays the shallow width only near that ordinate. The reciprocal frequency weight pays for the few resonant samples while the Perron denominator pays away from them. This uses the same analytic inputs and improves the exponential constant by a factor m/2. The majorant still discards sign across harmonics and includes |G(0)|². Its order n^(2−o(1)) is still far above the O(n) objective.
