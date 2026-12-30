# Which prime signs matter at an upper crossing?

The [previous crossing test](CrossProbe.md) can be realized by multiplicative functions on the full support. This rules out an estimate uniform over those twists. The genuine Möbius problem remains open. The twists vary with n and explicitly change the values at some primes. No original bound, principal window, RH or GRH is assumed.

## Geometry and the genuine population

Use the squarefree sites coprime to six in (n,√3 n], f = μ and the ordered quadratic form W with kernel K(x,y) = 1 + [3n² < 2xy ≤ 4n²]. Put L = log n and h = min(⌊n/75⌋,⌊√n⌋ bit_length(n)²). Thus h is comparable to √n L² eventually. Let X be real in [1.34n,1.36n], Y = 2n²/X. At each center t take (t−2h,t−h] and (t+3h,t+4h], called A−, A+ at X and B−, B+ at Y.

For large n all four are disjoint in (5n/4,5n/3). The A square has weight 2 and the B square weight 1. Across groups only A− by B− has weight 2. Indeed 3X > 2Y and 3Y > 2X with linear slack, and h=o(n). The one-way cross term for four signed totals is

    T(a,b,c,d) = (a+b)(c+d) + ac.

Select as core the sites congruent to 1 modulo 6 which are primes p or five times a prime p. These give signs −1 and +1 respectively. All other sites belong to the remainder.

### Counts and exceptions (hand argument)

Outside a set of X of measure O(n/L⁸), in each box the two core counts are asymptotic to h/(2L) and h/(10L), and the full signed sum is O(h/L⁸). Use the μ and Λ parts of [Matomäki et al., Theorem 3.1(i)](https://arxiv.org/pdf/2411.05770#page=26) at T=0, exponent 8, small fixed epsilon, base n and length h for the original windows, base n/5 and length h/5 for the divided ones. All starts lie in their respective dyadic ranges. Each start as a function of X has absolute derivative bounded above and away from zero, so the finitely many exceptional sets pull back with bounded loss. Use the [progression supremum](https://arxiv.org/pdf/2411.05770#page=3) on residues 1 and 5 for μ, on 1 for direct primes and 5 for the divided prime windows.

For clarity, the [Λ approximant (1.1)](https://arxiv.org/pdf/2411.05770#page=2) on either reduced class has sum H/2 + o(H) at length H. Apply alternating inclusion-exclusion to primes above 3 below R, truncating on either side of order √L. Counting multiples on the progression costs at most exp(O(L^0.6)) in floor errors since log R = O(L^0.1). The omitted symmetric sums are bounded by the tail of Σ (O(log L))^j/j! by the prime reciprocal estimate. This remains negligible after the normalization O(log R) by Mertens' product theorem. The surviving density is (1/6) times the factors above 3, hence 1/2 after normalization. Higher prime powers cost O(√n L) even by counting all squares and O(n^(1/3)L) further powers before weighting. On primes log p = L + O(1).

Consequently the core vector is asymptotic componentwise to −q with q = 2h/(5L), and the remainder to +q. By bilinearity, core/core, mixed and remainder/remainder divided by 5q² tend to 1, −2, 1 on good centers. The combined genuine tile is bounded by O(h²/L¹⁶). On exceptional centers use O(h²). Thus even including exceptions the mean absolute one-way tile over X is O(h²/L⁸) = O(n/L⁴). This is a normalized integral over alternative centers. It allocates no endpoints to a global matching. Summing a bound of this size over n/h tiles would still exceed the target, and an arbitrary disjoint selection need not be typical.

## Why multiplicativity alone leaves room

Choose one good center and m = ⌊h/(20L)⌋. For each orientation σ,τ = ±1 flip m core sites of original sign σ in A− and m of sign −σ in A+, and similarly with τ in B. Fix the choices within each group across comparisons. Each selected direct prime above n occurs in just one site. Each selected prime from 5p has n/4 < p < n/3. Its possible cofactor k satisfies 3 < k < 7 since √3 < 7/4, and coprimality to 6 leaves only 5.

Define χ completely multiplicatively by −1 at those 4m distinct primes and +1 at all others. Then μχ is multiplicative, agrees with μ below n/4, and on the band flips precisely the selected endpoints. All initial residue totals modulo six survive. The signs at primes are no longer all negative. Every unit-phase reading changes by at most 8m, so the same sublinear frequency-count energy comparison as in CrossProbe applies. This does not establish equality of individual conductor readings.

The changes sum to zero in each group, so both self terms vanish. With a common original W and separate linear terms U and V, the four new ordered forms are

    Wστ = W + Uσ + Vτ + 8m²στ.

The mixed terms need not vanish individually. The contrast W++ − W+− − W−+ + W−− equals 32m². Apply [gap refresh](GapRefresh.md) to each population independently. The spacing proof only uses unit signs and permanent endpoint removal. Each form changes by at most 32n bit_length(n). Consequently one refreshed absolute reading is at least 8m² − 32n bit_length(n), eventually of order at least n log² n. There is no endpoint reuse within a trial. This is a failure of uniformity across the class, with no assertion about a single fixed twist along a subsequence.

## Evidence

[Lean](PrimeTwist.lean) and [leanchecker on Nucleus](PrimeTwist.log) verify the two cofactor restrictions, the tile, balance, decomposition, conditional residual estimate, contrast, peak and conditional transfer. Geometry, analytic estimates, multiplicative realization and application of refresh are hand arguments.

[The script](twist88_check.py) checks products exactly at X=27n/20 and uses the smallest of the eight actual pool sizes for m. It reconstructs the twisted signs independently by visiting multiples on the squarefree support and checks every removed endpoint. [The CSV](twist88.csv) uses G for refreshed forms and p/m suffixes for orientations. Am through Bp are the four signed core sums. At n=432000 the genuine one-way split is 141610 − 270902 + 129368 = 76. The full genuine W is −2557 and G is −2733. These fixed centers and capped widths illustrate the identities only.
