# Three pairings, one charge

[PairCut](PairCut.md) · [PairRows](PairRows.md) · [PrimeLift](PrimeLift.md) · [Lean](PairCover.lean) · [Nucleus replay](PairCover.log) · [Integer experiment](cover215.py) · [Table](cover215.csv)

**Hand theorem.** Keep the physical sites, real windows and measure dy/X of PairCut. Fix 1/2 ≤ β < 1. Two distinct sites conflict if they share a prime p>H^β. Among the three matchings of four distinct sites use the first with both pairs conflict-free. A quadruple contributes its signed product once if any matching works, otherwise zero. Let F denote this ordered sum, D the unrestricted ordered sum on distinct sites and B the finite running maximum of 1 and ||S||₄/√H through Y as in PairCut. For 2≤X≤Y, 2≤H≤X^(2/3), uniformly,

    ⟨ |D−F| ⟩ ≪ B⁴ H^(5/2−β) / log(2H).

The constant can depend on β. Relative to B⁴ H² this saves a logarithm at the square-root cutoff and also a power H^(1/6) at β=2/3. B remains present. This estimate controls omitted signed configurations. It supplies no uniform bound for F. PairCut uses one prescribed matching at a lower cutoff. Here eligibility is the union, with no multiplicity for extra choices.

## The finite expansion

Write N for the number of supported sites and S for their sum of signs. Then

    D = S⁴ − (6N−8)S² + 3N(N−2).

For ordered sums on k distinct sites multiply by S and subtract k(N−k+1) times the ordered sum on k−1 sites, since a repeated sign squares to one. Start with 1,S. The identity follows for k up to three.

The conflict graph blocks all three matchings exactly when it contains a triangle or spanning star. Its indicator is the following signed count of labelled subgraphs, allowing extra edges.

| Required edges | Number of copies on four labels | Coefficient |
|---|---:|---:|
| triangle and free fourth | 4 | +1 |
| spanning star | 4 | +1 |
| triangle and pendant edge | 12 | −1 |
| complete graph minus one edge | 6 | +1 |
| complete graph | 1 | −1 |

This is checked in Lean on all 64 masks. Edges in order are 12,13,14,23,24,34. A fixed ordering of the three choices means their indicators sum to one minus the blocked indicator. Ordered tuples are correlations only. No disjointness across different tuples is claimed.

## Estimates

Write L=log(2H), R=H^(1−β), and use P for primes in (H^β,H] at least five. Let C_p be the clique of sites divisible by p, n_p its size and s_p its signed sum. Let m(x) count qualifying factors, d(x) the degree, and g(x) the signed sum of neighbors. Each edge has just one prime since two distinct shared primes would have product exceeding the difference. Two different cliques meet in at most one site. A triangle is either monochromatic or has three different labels. Use T_p=H/p. Then

    n_p ≤ 2T_p,    ||s_p||₄ ≪ B √T_p,    d(x) ≤ 2 R m(x).
    Σ_P T_p^u ≪ H^(u−β(u−1))/L    (fixed u>1).

These follow from the child recurrence in PairCut and the dyadic prime count in PairRows. In particular the p-free child differs from the child sum by at most one site. For every fixed nonnegative integer k and fixed finite t≥1,

    || Σ_{x in C_p} (1+m(x))^k ||_t ≪ T_p.

For integer t this is the marked-divisor argument of PairRows. Expand the kt-th moment over multiples of p from 1 to √3 X and group distinct extra primes. The bounded reciprocal sum gives O(X/p), then each site meets starts of measure ≤H/X and raising the inner sum costs (2T_p)^(t−1). Round t up for other cases. Consequently

    || Σ_x d(x)(1+m(x))^k ||_t ≪ Σ_P T_p² ≪ H^(2−β)/L.   (1)

**Stars.** The ordered three different neighbors of x contribute g(x)³−(3d(x)−2)g(x). Use the absolute cubic estimate of PairRows with α=β and d|g|≪d^(3/2)+|g|³. Since g vanishes at degree zero, (1) and d≤2Rm bound the whole integrated cost by O(B³ H^(5/2−3β/2)/L).

**Mixed triangles.** Given an ordered edge x,z there are at most m(x)m(z) mixed third sites. Choose different prime labels at x and z for the other two edges. Their cliques intersect at most once. Summing and using 2ab≤a²+b² gives a triangle count bounded by Σ d m². The free fourth contributes at most |S|+3 after summing its signs, so (1) and Hölder give O(B H^(5/2−β)/L). If an additional edge to the fourth is required, take its triangle endpoint as x. Even counting extensions absolutely costs at most

    Σ_{x~z} d(x)m(x)m(z) ≪ R Σ_x d(x)m(x)³.

Here the edge sum is ordered and a²b+ab²≤a³+b³ for nonnegative a,b. The integral is O(H^(3−2β)/L). This also bounds diamonds and complete graphs containing a mixed required triangle by a fixed union bound.

**One-prime triangles.** The free fourth gives S times the signed distinct triple in C_p, minus the three repeated-site corrections of total magnitude ≤3 n_p³. By Hölder the integrated bound is

    O(B⁴ √H Σ T_p^(3/2) + Σ T_p³)
      = O((B⁴ H^(2−β/2) + H^(3−2β))/L).

For a pendant edge at x in C_p first sum its fourth endpoint over all neighbors, correcting at most two repeated sites at cost ≤2 n_p³. The other two distinct triangle sites give (s_p−f(x))²−(n_p−1). The absolute contribution before integration is at most a constant times

    Σ_P [n_p³ + (s_p²+n_p+1) Σ_{x in C_p} d(x)].

The inner degree sum has L² norm O(R T_p) by the marked estimate. Hence the total integral is O(B² H^(3−2β)/L). Finally, in a diamond or complete graph without a mixed required triangle the two triangles sharing an edge must use the same prime. All four sites are in one clique. The distinct fourth polynomial there costs O(B⁴ Σ T_p²) after integration. No unsigned fourth clique count is used.

Combining the five estimates gives the displayed theorem. Absolute values are taken after the indicated signed sums. In particular counting all extensions absolutely in the free-fourth term would lose the needed saving.

## Scope and next test

The running maximum of 1 and ⟨F⟩/H² is comparable to B⁴. The upper bound follows from the polynomial and the error estimate. If the reverse comparison fails, choose near maximizers of B at cutoffs where B⁴ divided by that maximum diverges. Then B,H tend to infinity, ⟨D⟩/(B⁴H²) tends to one by the polynomial, and the error divided by B⁴H² tends to zero. This contradicts the assumed divergence. Bounded widths, including H<2, cost absolute constants.

Thus a one-sided uniform estimate on the eligible average suffices for HitGrid via PrimeLift. This is a reformulation of the remaining fourth moment. No estimate for W(g), independent cancellation or RH follows here. No principal window, RH, GRH, random signs or typical stopping assumption is used. Next isolate the contribution with exactly one available matching from those with two or three, using the arithmetic of the two forced conflicts. Permuting matching names alone cannot change the total.

## Evidence

Lean checks the mask criterion, coefficients, single charge, uniqueness arithmetic, distinct-sum polynomial steps, edge inequalities and exponent comparisons. The analytic estimates and transfers are hand proofs. Run python cover215.py > cover215.csv. Each unordered four-set represents 24 ordered tuples. The two last controls permute signs and preserve their total. The scan deliberately selects the first width-120 window on the displayed progression containing a mixed triangle. At X=14720 its sites 14729,14773,14807 have pairwise gcds 11,13,17. At β=1/2 the actual D=1320 splits into eligible −816 and blocked +2136. The same support and total after shuffling give +1632 and −312. These are individual windows. The table counts mixed triangles without ordering. No distribution claim follows.
