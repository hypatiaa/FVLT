# Six cells around the product boundaries

**Uniform hand result.** On the physical grid enlarge each of the two [boundary cells](BoundaryPath.md) by one neighbor on each side. Across these six cells there are at most 3D ordered products for D sites. Consequently the part of the strip inside these cells has absolute signed sum at most 3D. A site can have two partners of one color, even after the specified refresh. This is a bound on total cost. It does not provide a matching of all those pairs.

## Geometry and a collision

Keep the [physical phases](PhysicalFold.md), z(a) = log(a/(3^(1/4)n))/log(√(4/3)), u = frac((z(a)+z(b)+3)/6), and the ordinary grid of dyadic size Q ≥ max(n,256). The sites are distinct squarefree integers coprime to six in (n,√3 n]. Use either the full population or a subset with signs g(a) = μ(a). Denote the cells at 1/3 and 2/3 and their immediate neighbors by lower and upper respectively. The two groups have different colors.

For n = 251, Q = 256, the lower cells are 84 through 86, numbered from zero. The condition on t = z(a)+z(b) is −132/128 ≤ t < −123/128. With a = 281 both 335 and 337 qualify. The identity (ab)²/(3n⁴) = (4/3)^t gives the two outer integer inequalities in WideCollar.collision. This example uses the full population. At n = 400 even the refreshed population has the lower partners 569 and 571 for 421.

## Why the widened region is affordable

The outer edge is at distance at most 5/(3Q) from its boundary. Therefore each edge has endpoint sum within 10/Q of −1 or +1. No other lift occurs since |z| < 48/25 by [the earlier width check](BoundaryPath.lean). Four alternating steps starting lower force the last coordinate minus the first to be at least 4(1−10/256) = 123/32. This exceeds 96/25 by 3/800. Reverse the walk if it starts upper. The argument permits repeated vertices.

For fixed a, the inverse derivative db/du equals 3 log(4/3)b. Over three cells the range in b is shorter than 9 log(4/3)√3 n/Q < 6. At most two integers coprime to six fit there. In the lower color, b < (3/2)n exp(5 log(4/3)/256) < 1.515n, so the width is less than 9·0.29·1.515 < 4. Here log(4/3) < 0.29 follows from the first four terms of exp(0.29), and exp(x) ≤ 1/(1−x) for 0 ≤ x < 1 gives the second bound.

The [candidate packing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134-L146) imposes distinctness before aggregation. Here separate the first and second neighbor of each color in numerical order. Index a site by its neighbor rank, starting at zero, and attach each unordered edge to the corresponding index at each end. A loop takes one index. This auxiliary graph uses at most 2D indices and each index has at most one partner per color. Any alternating walk projects to one on the original sites. The [short path count](BoundaryPath.md) therefore gives at most 3/2 ordered entries per index on average, including loops. Each original product has been counted once.

An equivalent single accounting on physical sites follows because this bound holds on every induced subset. Give each site one budget of three units. Assign each ordered entry to one of its two endpoints, charging one unit there. Such an assignment exists by Hall's theorem applied to entries versus units. Any collection of entries has endpoint union U, hence size at most 3|U| by the induced bound. The indices create no new arithmetic sites or independent matching credits.

## Signs after refresh

The [refresh](GapRefresh.md) stops with no eligible opposite partner in a whole sweep. Sites two apart have nearest distance two, so if both survive their signs agree. Every doubled lower row therefore reinforces before any additional strip cut. Two upper partners can be four apart. If their signs differ, both must have a nearer neighbor two away or else a distance-four anchor could remove an opposite. The intervening midpoint is divisible by three, so the two nearer partners are external.

At n = 2045 the refreshed site 2377 has opposite upper partners 3517 and 3521. Their products straddle the boundary,

    8,359,909 < 2n² = 8,364,050 < 8,369,417.

The two signs cancel on the uncut row. Only one contributes to the strip. This rules out transferring uncut cancellation by simply dropping the mask.

| Refreshed n | D | Ordered six-cell entries | Doubled rows | Opposed | M² | Strip interior | Strip in six cells | W |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 400 | 22 | 8 | 1 | 0 | 100 | 48 | 2 | 150 |
| 900 | 91 | 56 | 9 | 0 | 121 | 134 | −1 | 254 |
| 2045 | 164 | 78 | 19 | 1 | 100 | 79 | 4 | 183 |
| 4096 | 351 | 172 | 27 | 0 | 225 | −273 | −16 | −64 |

The [script](wide77_check.py) checks the grid decisions by rational intervals, the auxiliary graph and the doubled rows. The 2045 witness was found by searching near powers of two and then checked exactly. See [all cases](wide77.csv). The constant is M² with M = Σg. The interior excludes the six cells. This is a physical product partition of the reconstructed conductor sum, with no separate claim on any single digit.

[Lean](WideCollar.lean) and [Nucleus replay](WideCollar.log) cover the power inequalities, alternating walk, residue spacing, sign arithmetic, component and total counts under the stated bounds, and conditional transfer. The geometric estimates, graph construction, Hall argument and refresh reasoning are hand proofs. No principal window, original cancellation bound, RH or GRH is assumed. The constant plus interior still needs an independent O(n) bound.
