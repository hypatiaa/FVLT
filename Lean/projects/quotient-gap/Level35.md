# The first mixed Ω slice

[Lean statements](Level35.lean) · [Reproduce](level_check.py) · [Cases](level.csv)

Let H = floor(√3 n) and use the squarefree sites coprime to 6 in (n,H]. Write d = ga < e = gb with g = gcd(d,e). Each unordered term has weight μ(a)μ(b)(1+[3n² < 2g²ab ≤ 4n²]). The ordered off-diagonal sum counts each twice. The preceding [large-gcd result](GcdRay.md) treats 35g > H. Here we isolate the part F of the smaller shared sum S with

    g > 1,   35g ≤ H < 37g.

This differs from fixing b = 35. The same g can support prime pairs as well as pairs containing 35. Keeping both is essential.

## Exact local interaction

The lower limit gives 20g < n < 23g. Thus the only possible reduced labels are 23,29,31,35. Each is present exactly when coprime to g, for g squarefree and coprime to six. The four labels are pairwise coprime. The prime sites are at Ω(g)+1 and the composite site at Ω(g)+2. Let A,B,C,D be their zero-one presence flags in that order. Here C as a flag is local to the block formula.

    L = [3n² < 1334g²],   U = [899g² ≤ 2n²],   L+U ≤ 1.
    B_g = (1+L)AB + 2AC + (1+U)BC − D(2A+B+C).
    F = 2 Σ_g B_g.

The coefficients follow by substituting the six products into the strip. The reciprocal readings c_d(e)c_e(d)/φ(g)² give exactly the same signs. A complete block has B_g = L+U. Removing only 35 adds four. Removing only 31 leaves L−2. In all cases −2 ≤ B_g ≤ 5. In particular |F| ≤ 10 floor(H/35) ≤ 10n.

## No-reuse audit

Within this slice the ratio of distinct multipliers is less than 37/35, whereas distinct ordered cofactor labels have ratio at least 31/29 > 37/35. Thus different blocks are vertex-disjoint. Inside a complete block there are three ways to split four sites into two disjoint pairs. Their positive and negative weight magnitudes are

    (1+L, 1),  (2, 1),  (1+U, 2).

An equal opposite pairing exists exactly when L = 0. Only one split can be spent. The full six-edge sum is an algebraic identity, never six units of matching capacity. Charging the entire block its absolute residual once requires no partners elsewhere.

At n = 640, H = 1108. Of g = 30,31 only 31 is eligible. Cofactor 31 disappears, L = 1 and F = −2. The edges (899,1085) and (667,899) have gcds 31 and 29. The latter satisfies 37g ≤ H < 41g. The same site 899 occurs in both slices. This collision persists on multiplying n and every site by any squarefree t coprime to 6·23·29·31·35, since the squared inequalities scale exactly. Independent matching budgets for successive slices would double count.

## Why the net contribution is eventually positive

Here is a hand proof. The multiplier interval is (√3 n/37, √3 n/35]. Squarefree integers coprime to six have positive density δ = (1/3) ∏_{p≥5 prime}(1−1/p²). Conditional on that population, avoidance of each fixed prime p ≥ 5 has limiting frequency p/(p+1). For any finite set these events are independent in the limit. Indeed for a fixed prime cutoff the Chinese remainder theorem gives exact residue proportions modulo the product of the prime squares and six. Larger square divisors remove at most √3 n times the sum of j⁻² beyond the cutoff. Dividing by n and taking the cutoff to infinity proves the assertion on any fixed proportional interval. The same argument applies to intervals cut by L or U.

Consequently the four limiting means are a = 23/24, b = 29/30, c = 31/32, d = (5/6)(7/8) = 35/48. Since the flags depend on disjoint prime sets, the mean of the base part is

    ab + 2ac + bc − d(2a+b+c) > 4/5.

The boundary terms are nonnegative. Thus liminf F/n ≥ 2δ√3(1/35−1/37)·4/5 > 0. This explains how negative blocks coexist with a positive linear total. This is a fixed-slice result. Its density errors have no asserted uniformity in a growing set of primes.

## Remaining estimate

At n = 900 only g = 43 occurs and the complete block has L = 1, U = 0. The ordered decomposition is −424 coprime, +222 from the remaining smaller shared terms, +2 from this slice and +200 from the large-gcd tail. Exact cancellation at this cutoff supplies no uniform comparison.

Writing C for the coprime off-diagonal sum again, |C+S| = O(n) is equivalent to |C+(S−F)| = O(n). The calculation controls one transition without a principal-window estimate, RH or GRH. A proof for all levels still needs a joint signed estimate and ownership of any matching endpoints across blocks. Fixed-slice bounds alone cannot be summed with a uniform constant without further control.

Lean checks the arithmetic window, candidate list, spacing, ordered label separation, kernel weights, flag formulas, finite bound, perfect matching criterion, overlap arithmetic, rational mean inequality and conditional transfer. The density proof and application to the full arithmetic population are hand arguments. The script tests twelve cutoffs and compares against direct enumeration of the listed bands through 2000.
