# Four distinct prime families and disjoint excursions

[HitTree](HitTree.md) removed triples. Here a different divisor partition lets us also absorb the 2+2 and 2+1+1 patterns. The sole remaining test below is **equivalent to the open [HitGrid](HitGrid.md) fourth moment**, with a constant loss and no logarithmic loss. It is sufficient for the hit estimate. No converse from the hit estimate is assumed. No independent saving in the exponent for the full arithmetic sum, W or RH is claimed.

## One owner per site

Fix n≥1. The band is n < x ≤ floor(√3 n), h=ceil(cuberoot n). Write f(x)=μ(x) on sites coprime to six and zero otherwise. For each dyadic 1≤L<h² use every contained interval of L consecutive integers. Skip empty scales. The partition is fixed across the band for each L.

Put K=max(1,floor(log₂ L)), A=ceil(L/K). On every supported site take the largest prime p. If p>A use owner q=p. Otherwise multiply prime factors in decreasing order until the product q first exceeds L/8. Use the empty product if it already qualifies. This always terminates since L≤n<x. The two sorts of labels are disjoint. For x=qa squarefree, gcd(q,a)=1 and f(x)=μ(q)μ(a). Thus the family sum at Fourier variable s is μ(q) times the sum of μ(a) exp(π i s q a) over the assigned cofactors in the interval. This is the original pen with the owner mask and dilation retained. At s=0 write v_q for its real value. Grouping by owner does not assume any sign cancellation.

Write r_q for family population, S=Σ v_q, P=Σ v_q², T=Σ v_q³ and D=Σ v_q⁴ in one window. All the bounds below through the packing equivalence also work for arbitrary sign choices on this support.

## Why the repeated terms are affordable

The composite-prefix rule (also allowing a single factor) gives r_q≤8 by spacing. Prime owners p>L occur at most once. For A<p≤L, r_p≤1+L/p, so r_p(r_p−1)≤2L²/p². Hence

    P ≤ Σ r_q² ≤ 8L + 2L² E,     E = Σ_{A<p≤L} 1/p².

For K≥4 the primes in (m,2m] each divide binom(2m,m)≤4^m. Their count is at most 2m/log₂ m. Sum the reciprocal squares on m=A,2A,4A,... to get E≤4/(A log₂ A). Since K≤2^(K/2) by induction from 4, log₂ A≥K/2. Thus LE≤8 and P≤24L. For K<4 the bound follows directly from P≤L² and L≤15. This is a deterministic replacement for the larger population cap obtained by ignoring prime sparsity. The large-prime family size can grow with L.

## Signed expansion and the remaining test

Let Q be the ordered sum of products of four distinct owner values. By adding owners one at a time, the increment for a new value v is 4v(S³−3PS+2T) in terms of the old sums. The parenthesis counts ordered distinct triples by inclusion-exclusion. Starting at zero gives

    Q = S⁴ − 6PS² + 3P² + 8TS − 6D.

The five ordered contributions to S⁴ are D, 4(TS−D), 3(P²−D), 6(PS²−P²−2TS+2D) and Q. The third term costs at most 1728L². Use D≤P² and |8TS|≤4PS²+4D by summing the two squares (v_q S ± v_q²)². Completing the square in S² gives

    S⁴/2 − 57P² ≤ Q ≤ S⁴ + 3P².

Consequently the sum of negative parts costs at most 57·576 nL². Windows with S²≤16P have S⁴≤147456L². On the remaining windows Q≥S⁴/4. Define w(I)=Q(I) if S²>16P and zero otherwise. Set F(n,L) to the maximum of Σ w(I) over pairwise site-disjoint length-L windows in this band.

**Equivalent obligation.** Is F(n,L) ≤ C nL for an absolute C and all such n,L?

* Forward to HitGrid. Split starts by their residue modulo L. Each residue gives disjoint intervals. Hence Σ w≤LF, and M(L)=Σ S⁴≤4LF+147456 nL². These are alternative packings for counting the sliding statistic, never additive physical matching rights.
* Reverse, using all dyadic widths. Suppose M(l)≤C n l² for all dyadic l≤L. Fix any disjoint collection of length-L windows. For a common grid shift modulo L partition each window into maximal contained dyadic cells. There are at most two per width l, since the parent of each proper maximal cell must cross an end. Cells in the partition are disjoint across all selected windows. No padding is used. Let Z_l be the vector indexed by selected windows, summing their cells at width l. Its fourth power norm is at most eight times the sum of fourth powers over all aligned contained l-cells by (a+b)⁴≤8(a⁴+b⁴). Average over the L shifts. Every contained l-cell aligns with probability 1/l, so the mean fourth power norm is at most 8C n l. The vector of original sums equals Σ Z_l for **each** shift. By the triangle inequality, averaging and fourth-root concavity its fourth norm is at most Σ (8C n l)^(1/4) ≤ (8C nL)^(1/4)/(1−2^(−1/4)). Thus F≤[8C/(1−2^(−1/4))⁴+1728] nL by Q≤S⁴+3P² and at most n/L selected windows. This direction does not follow just by dividing one sliding total by L.

The proof changes the representation of the open estimate. Prime-generated signs have not yet been used quantitatively. The signed sum within each exceptional window must be controlled. Compensation from negative windows cannot hide growth of larger order. No independence, principal window, RH or GRH input enters.

## Exact experiment

Run python block209.py > block209.csv with NumPy installed, then python audit209.py alongside triple208.csv. [Generator](block209.py) · [Table](block209.csv) · [Cross-check](audit209.py) · [Previous totals](triple208.csv).

The three walks use the original, shuffled and clustered signs from HitTree. All 36 fourth moments reproduce. The script verifies the expansion by enumeration at three starts per small case. E22 and E211 are ordered pattern sums. Qplus includes all positive Q. tail_Q keeps only S²>16P. repeated_sites counts sliding incidences in nonsingleton families. Components join overlapping tail windows, disjoint counts the greedy maximum cardinality, and max_disjoint_Q optimizes weight by the recurrence best(i)=max(best(i−1),w_i+best(i−L)), initialized at zero. selected_count breaks equal weight ties by larger count.

At n=1000000, L=8192, the actual 2+2 term was 13944199387536 against M=17278536184250. All 164 exceptional windows start between 1175218 and 1175397 inclusive. They share 8013 sites. Their Q sum is 184196461872 but the maximum disjoint weight is 1200793344, just one window. The permutation has none. The clustered walk gives 32259 exceptional windows, at most four disjoint, with maximum disjoint weight 153461121515376. These finite comparisons show no uniform arithmetic advantage. The audit reconstructs P using pair incidences, Q using elementary symmetric sums, and weighted selection by predecessor search.

[Lean source](PrimeBlock.lean) · [Nucleus replay](PrimeBlock.log). Lean checks spacing algebra, the conditional energy cap, the polynomial update, cubic and diagonal bounds, comparison, clipping, tail bounds and disjoint residue transfer. The owner construction, binomial estimate, combinatorial interpretation, grid averaging converse and numerical experiment are separate hand or computational work.

Next test the actual cofactor signs inside the maximizing intervals against controls that retain owner populations and vary only the relative family orientation. An order gain still requires a uniform argument.
