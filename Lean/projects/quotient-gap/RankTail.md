# How much signed mass can the crossing rows select?

The hand estimate for the change caused by disjoint removals improves from exponent 149/150 to 99/100 on the logarithm. Write L = log n. Under the spacing and physical translation conditions of [MixedShift](MixedShift.md),

    Σ_pairs |B(δ_a−δ_b,f)| ≪ n L^(99/100),
    |W(g)−W(f)| ≪ n L^(99/100).

The full input f is F(k) = μ(k) 1[(k,6)=1] on n < k ≤ √3 n and zero outside. The survivors are g, the removed pairs form p = f−g, and W(x) = B(x,x) for the symmetric product kernel 1 + 1[3n² < 2ab ≤ 4n²] at zero shift. No original bound, principal window, RH or GRH is assumed.

## Keep the exceptional distribution

At dyadic width h = 2^j use H = floor(√h). Orient each of the m_h disjoint pair readings to give its absolute value and let T_h be their sum. Freeze these choices. Let S_h consist of the s_h sites k where the resulting signed sum of kernel differences is nonzero. By the overlap and interval shift argument in [MixedShift](MixedShift.md),

    T_h ≤ 8 Σ_{k in S_h} x(k) + 2 m_h (H−1),
    x(k) = |Σ_{0≤r<H} F(k+r)| / H.

Here F inside the average extends beyond the site band. Each selected start contributes once at this width with coefficient bounded by eight. Pair endpoints are assigned once across the construction. The moving averages can overlap and are estimates for the original sum, never extra matching capacity.

For sufficiently large H put ℓ = log H and let M be the full dyadic mean on [n,2n]. The [Mertens estimate](https://arxiv.org/abs/2208.06141) and the convolution over powers of two and three in MixedShift give |M| ≪ 1/L. Apply [Matomäki and Radziwiłł, Theorem 1](https://arxiv.org/pdf/1501.04585#page=1) to the real multiplicative function F with X = n. At threshold δ the exceptional count is bounded by

    ≪ n δ^(−2) (ℓ^(1/3) exp(−δℓ/25) + L^(−1/50)).

Choose δ = 100 log L / ℓ + t for each t > 0. Absorbing the theorem's baseline and endpoint conventions, take

    b_h = |M| + C log ℓ / ℓ + 2/H + 100 log L / ℓ.

The exponential is at most L^(−4), ℓ ≤ L, and δ ≥ t. Consequently

    #{k in S_h : x(k) > b_h + t} ≤ A/t²,    A = C₁ n L^(−1/50).

The estimate holds even if S_h contains every exceptional start. Sort its values in decreasing order. For 0 < t < x_k−b_h at least k values exceed b_h+t. Passing to the limit from below handles ties. Thus

    k max(x_k−b_h,0)² ≤ A,
    max(x_k−b_h,0) ≤ 2√A (√k−√(k−1)),
    Σ_{S_h} x ≤ s_h b_h + 2√(s_h A).

## Summing widths

Since m_h ≤ 1+n/h and h ≤ n, the endpoint allowances sum to O(n). A fixed number of small widths costs O(n) directly. On the rest ℓ is comparable to j and Σ b_h ≪ 1 + (log L)² by harmonic summation. With ρ_h = s_h/n the resulting bound is

    Σ_h T_h ≪ n (1 + Σ_h ρ_h b_h + L^(−1/100) Σ_h √ρ_h).

There are O(L) widths and ρ_h ≤ 1. This proves the first estimate. Apply W(g)−W(f) = W(p)−2B(p,f) and the [96n removed-square bound](RemovedBand.md) to obtain the second. Uniformity over physical translations passes to probability averages and, with a factor two, differences of successive averages.

An abstract list of n equal excesses √(A/n) saturates the order of the rank estimate. This example concerns the tail inequality alone. It says nothing about realizability by Möbius values. Further progress could exploit the actual support sizes or signed dependence between widths. A linear change estimate would still leave W(f) uncontrolled.

## Reproduction and scope

At n = 200000 and h = 64, H = 8, six pairs select 778 of 146410 starts. The selected absolute moving sums total 1001 before division by eight. The oriented smoothed value is 177/8 against an original 23, a discrepancy of 7/8. The [integer tests](rank80_check.py) use baseline zero and measure the maximum of k x_k² directly on both lists. The [table](rank80.csv) scales those maxima by H². These checks establish no asymptotic constants.

[Lean](RankTail.lean) and the [Nucleus replay](RankTail.log) verify the strict threshold limit, telescoping, summation, baseline and conditional transfer. The external analytic inputs, selection of the sorted list, geometric application and asymptotic estimates are hand arguments.
