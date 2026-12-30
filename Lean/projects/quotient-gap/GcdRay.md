# Which shared factors matter at square-root scale?

[Lean](GcdRay.lean) · [Exact checks](ray_check.py) · [Results](ray.csv)

Let n be a positive integer, H = floor(√3 n), and V the D squarefree integers in (n,H] coprime to six. Then D ≤ n. Use the ordered sum W of μ(d)μ(e)K(d,e), where K = 1 + [3n² < 2de ≤ 4n²]. At the square cutoff n² the target is O(n).

Write Δ for the diagonal and split the remaining terms by g = gcd(d,e).

| Part | Condition |
|---|---|
| C | g = 1 |
| S | 1 < g and 35g ≤ H |
| T | g > 1 and 35g > H |

**Result.** For all sufficiently large n, T is bounded above and below by positive constant multiples of n. The upper bound 0 ≤ T ≤ 40D holds for every n. Since 0 ≤ Δ ≤ 2D, the outstanding signed estimate is exactly |C+S| = O(n), up to an additive 42n in either transfer. This reduction uses no principal-window estimate, RH or GRH.

## The common sign disappears

For d < e write d = ga and e = gb. Squarefreeness implies that g,a,b are pairwise coprime and squarefree. Then μ(d)μ(e) = μ(a)μ(b). The strip condition is 3n² < 2g²ab ≤ 4n². For fixed a,b, admissible multipliers satisfy n/a < g ≤ H/b, gcd(g,6ab) = 1 and squarefreeness. Every multiplier contributes with the same sign. The interval cannot contain both 1 and a larger integer because its endpoint ratio is less than two. Hence a coprime pair and its strict dilations never coexist in this band.

On this fixed reduced pair, distinct admissible g,h never share an endpoint. Equality ga = hb would force a to divide hb despite gcd(a,hb) = 1 and a > 1. The other crossing follows by exchanging g,h. The inequality a > 1 follows from H < 2n. Different reduced pairs can share sites. A sum of their sizes would overstate disjoint matching capacity.

## A positive tail with a single budget per row

When 35g > H, both a and b are strictly below 35. A squarefree number above one coprime to six in that range is prime because the least product of two distinct eligible primes is 5·7. Consequently all these terms are positive. The threshold cannot be relaxed to include cofactor 35 indiscriminately. At n = 22g the endpoints 23g,35g are in the band with negative product sign for squarefree g coprime to 6·23·35. Taking n = ceil(35g/√3) also works for large such g and brings H/g arbitrarily close to 35.

For a fixed first site d take P = {5,7,11,13,17,19,23,29,31}. Each neighbor e in T replaces a prime a from P dividing d by a prime b in P absent from d. Indeed a = d/g, b = e/g, and squarefreeness of e excludes b dividing g. The address (a,b) recovers e = (d/a)b. With k present labels there are at most k(9−k) ≤ 20 destinations. Each weight is at most two. Assign one charge of at most 40 to each first site. This bounds T without spending any cancellation partners. It does not assert that the entire tail is a matching.

For a lower bound take the single reduced pair (5,7). Each squarefree g in (n/5,√3 n/7] coprime to 210 yields a disjoint pair in T for large n. In this interval of length L there are 48L/210 + O(1) integers coprime to 210. Discarding all multiples of j² for j ≥ 11 costs at most L/10 + O(√n) by summing through the square root of the upper endpoint and telescoping 1/(j(j−1)). A positive linear population remains. Each contributes at least two in the ordered convention.

## What happened at 900?

| n | C | S | T | Off diagonal | Δ |
|---:|---:|---:|---:|---:|---:|
| 899 | −432 | 218 | 200 | −14 | 254 |
| 900 | −424 | 224 | 200 | 0 | 254 |
| 901 | −312 | 218 | 192 | 98 | 254 |
| 184020 | 9268 | −112450 | 38850 | −64332 | 51554 |

The zero depends on all three contributions. The code computes sums on common multiples with exact prefix arithmetic and subtracts proper multiples in descending order to recover exact gcds. It cross-checks T by prime replacement at all eleven cutoffs and every gcd by direct enumeration through n = 2000 for the listed cases. Each unordered pair contributes twice to the ordered formula, once per orientation. There is no doubling of usable endpoints.

## Scope

Lean checks the common sign algebra, upper strip rescaling, cofactor exclusions, sign implication, a cutoff example, fixed-pair disjointness, the nine-label bound with address hypotheses, summation and scalar reduction. The identification of arithmetic inputs with those hypotheses, the lower density count and the limiting sharpness argument are hand proofs. The proof leaves all interaction between distinct reduced pairs in C+S open. In particular the sign of S can change, and a bound based only on cancellation along a fixed reduced pair cannot explain the observed compensation.
