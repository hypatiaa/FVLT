# Shared prime overlaps beyond the owner partition

[PrimeBlock](PrimeBlock.md) and [PrimeDepth](PrimeDepth.md) retain one owner per site. Here we account for **every shared prime above the same cutoff**, including those hidden by the choice of an owner. No deletion of high-degree sites is needed. The connected four-site cost is O(n L (1+log L)²), below the fourth moment scale for growing L. The remaining signed estimate is equivalent up to constants to [HitGrid](HitGrid.md), not an independent proof of it.

## What is counted

Fix n≥1, h=ceil(cuberoot n), an integer width 1≤L<h², and all contained windows I of length L in (n,floor(√3 n)]. Only squarefree sites coprime to six are vertices. Use f(x)=μ(x) or real controls of absolute value at most one on that support. Write S=Σ_I f, M=Σ_windows S⁴ and B=nL². Empty scales need no estimate.

Use K=max(1,floor(log₂ L)), H=ceil(L/K). As before assign x its largest prime when that exceeds H and otherwise the first descending prime product exceeding L/8 (empty product allowed). Define x~y in the window by equality, equal owner, or a prime p>H dividing both. The relation is symmetric and includes loops. Each pair is counted once even if reasons coincide. Distinct sites cannot share two primes above H because H²≥L and their difference is less than L. Each shared large prime therefore also gives the depth-one reading of PrimeDepth since its square exceeds the gap.

For each window let Q be the sum of products over ordered four-tuples with **no related pair**. All four sites are distinct and so are their owners. They may share smaller primes. The surviving products retain their signs. Define Q_free=Σ_windows Q. Window and tuple counts are correlations only, never disjoint matching credits. No use is made of a principal window, RH, GRH or favorable distribution of the signs.

## Arithmetic control of large degrees

Write d(x) for the number of related sites including x. Put A=Σd, Y=Σd², Z=Σd³ within the window. Small-prime prefix groups contain at most eight sites. At a large prime p in (H,L], r multiples satisfy r(r−1)≤2L²/p². Thus A≤8L+2L²Σ 1/p²≤24L by the binomial estimate in PrimeBlock for K≥4. For K<4 use A≤L²≤15L. This upper bound counts a large-prime owner clique only through its prime.

For all integers 1≤x≤2n put z(x)=Σ_{H<p≤L, p divides x} L/p. Then d(x)≤8+2z(x). Each term counts potential neighbors on both sides, with no random independence. Let a_p=L/p² and X=Σa_p≤8. For K<4 the same bound on X follows from Σ_{m>H} m^(−2)≤1/H. Expand z³ into ordered prime triples. For distinct primes the count of common multiples up to 2n is at most 2n divided by their product. For two equal primes use (L/p)²/p ≤ K a_p, and for three use (L/p)³/p ≤ K² a_p. Overcounting by nonnegative terms gives

    Σ_{x≤2n} z(x)³ ≤ 2n (X³ + 3K X² + K² X) ≤ 1424 n K².

This uses counting from 1, so no additive rounding loss per triple. Since d³≤2048+32z³ and each site meets at most L windows,

    Σ_windows Z ≤ 49664 n L K² ≤ 99328 B.

Here K²≤2L by checking K≤4 then induction. The stronger first estimate also applies to the sum of Z over any disjoint collection with the L factor omitted, since each site then occurs at most once.

## The signed transfer

Expand the six factors (1−1_{x_i~x_j}) in Q. In each selected graph on the four labeled positions the constrained variables may coincide. The unconstrained positions still sum to S with their signs.

| Selected edges | Number of graphs | Absolute cost per graph |
|---|---:|---:|
| Empty | 1 | main term S⁴ |
| One edge | 6 | A S² |
| Connected triple and one isolate | 16 | Y abs(S) |
| Two disjoint edges | 3 | A² |
| Connected on all four | 38 | Z |

A connected triple contains a two-edge path. A connected four-position graph contains a spanning star or a path. The star has Z assignments. For the path, sum d(x)d(y) over oriented related pairs. The inequality 2ab≤a²+b² and symmetry bound this by Z. Thus all connected four-position contributions taken in absolute value cost at most 38·49664 n L K² over all windows. The gain here is specific to connected constraints.

Use 2Y abs(S)≤A S²+Z, then 14A S²≤S⁴/2+98A². This yields

    |S⁴−Q| ≤ S⁴/2 + 101 A² + 46 Z.
    |M−Q_free| ≤ M/2 + 4627264 B.

Consequently Q_free≤C B implies M≤(2C+9254528) B. Conversely M≤C B gives Q_free≤(3C/2+4627264) B. In fact the same estimate bounds the sum of per-window absolute discrepancies, so the negative parts of Q cost at most 4627264 B. These are transfers with deliberately loose constants. The order for M, p(h), W₀ and W remains open. The remaining gain must come from arithmetic beyond the support estimates here.

## Why a degree calculation matters

Consider an abstract conflict graph with d positive leaves, one negative center joined to every leaf and d−1 isolated negative sites, with loops understood. S=0 and A=4d on 2d sites. The independent-set generating polynomial with signed vertex weights is (1+t)(1−t²)^(d−1) − t(1−t)^(d−1). Its fourth coefficient times 24 is 4d(d−1)(d−2). Thus a linear pair count alone cannot control the signed discrepancy in both directions. This family is a graph control, not a Möbius counterexample. Deleting degree above √L would cost O(√L) sites per window by the pair bound and would change the tested population. The arithmetic estimate above retains it.

## Reproducible evidence

Run python overlap211.py > overlap211.csv with NumPy, then python audit211.py. [Generator](overlap211.py) · [Table](overlap211.csv) · [Independent calculation](audit211.py). The table records 39 windows in three modes including the previously selected peak and two neighboring starts. The permutation preserves support and counts. The cluster assigns the first h² occupied sites positive signs and alternates on the rest. These are finite diagnostics. The main calculation uses deletion and inclusion of vertices in each component, multiplying signed independence polynomials through degree four. At n=1000 it also checks direct enumeration and all 64 inclusion-exclusion masks.

At n=1000000, L=8192 and start 1175313, 201 owner pairs gain 151 additional unordered conflicts. The actual signed total changes from 1200793344 to 1216142352. The permutation changes from 7991664 to 7964112. Excluding more pairs need not decrease a signed sum. The independent check factors the peak by trial division and removes each new edge sequentially, subtracting the contribution of compatible completions before removing the next edge. It also enumerates the star control through d=15.

[Lean](PrimeOverlap.lean) · [Nucleus replay](PrimeOverlap.log). Lean checks the coprime spacing obstruction, path and wedge algebra, numerical pattern count, discrepancy estimates, multiples bound, triple aggregation given the per-triple bound, incidence summation, transfer and star polynomial arithmetic. The graph classification, spanning-tree counting, arithmetic instantiation and polynomial interpretation are hand proofs. No generic graph theorem or final Möbius bound is claimed in Lean.

Next test the signed contribution of the four remaining positions under the small-prime dilation identities. Preserve the actual windows, including partially clipped cofactor intervals.
