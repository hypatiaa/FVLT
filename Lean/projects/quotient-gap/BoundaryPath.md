# A single boundary charge for all conductor digits

**Hand result.** One shifted grid replaces the physical conductor expansion by a finite list of averaged digits with error at most 2D/3 for D surviving sites. The entire correction uses disjoint unordered pairs and singletons. On the ordinary grid it costs at most D in disjoint components of at most four vertices. Controlling the signed bulk remains open.

## Keep the same cells

Use [physical phases](PhysicalFold.md) z(a) = log(a/(3^(1/4)n))/log(√(4/3)) on squarefree integers coprime to six in (n,√3 n]. Each surviving site has weight g(a) = μ(a). Put M = Σg. For an ordered product set u = frac((z(a)+z(b)+3)/6). The strip reading h(u) is one between 1/3 and 2/3, half at equality and zero elsewhere. The original product boundaries are never hit.

Choose Q = 2^K ≥ max(n,256). For a fixed offset s in {0,1,2}, use cells starting at (3k+s)/(3Q) of length 1/Q modulo one. Let U_j be the average of h(2^j u mod 1) over the **whole cell** containing the observation. These averages use Lebesgue length. They do not presuppose any distribution for Möbius sites. Set B_j = Σ g(a)g(b) U_j over ordered pairs. Then

    T_j = (−1/2)^j (B_j−M²/3)
    W = 4M²/3 + Σ_{0≤j<K} (T_j−T_{j+1}) + R
    R = Σ g(a)g(b) (h(u)−U_0).

Indeed [twisted doubling](PhysicalFold.lean) becomes ordinary doubling in u. Linearity averages its digits on each cell. For j ≥ K each cell spans an integer number of turns so B_j = M²/3. Only the two original boundary cells can contribute to R. Taking absolute values separately at every depth would lose this localization. The offset is fixed before evaluation. The three trials in the table are alternatives.

The comparison with [sum_conditions_le](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134-L146) is the use of one aggregate allowance with a distinctness check. Here it is obtained by a direct finite projection and an incidence argument. No analytic theorem is imported.

## Why one shifted cell is a matching

Take s = Q mod 3. The lower boundary lies on a grid edge. Only the cell at the upper boundary can be partial. Taking s = 2Q mod 3 reverses the roles. In a partial cell the included fraction is 1/3 or 2/3. For fixed a the possible b lie in a single interval because |z(a)+z(b)| < 4 and no other lift of the boundary is in range. Its length after restriction to the site band is bounded by

    √3 n · 3 log(4/3) / Q < 2.

This follows by differentiating b with respect to u and using log(4/3) < 1/3. Distinct sites are odd integers at least two apart. Thus each site has at most one partner, possibly itself. Symmetry makes the partial relation an involution on its domain. Each ordered entry costs at most 2/3. A nonloop pair pays for both orders with its two distinct vertices. Hence |R| ≤ 2D/3 with no endpoint reuse.

## Why the ordinary grid also works

For s = 0 color an edge by its boundary. Each color separately satisfies the preceding partner test. The two may share endpoints. From 3^121 < 4^96 one has |z| < 48/25. Lower edges have endpoint sum within 3/128 of −1 and upper edges within 3/128 of +1. Four alternating steps starting lower would increase z by at least 4−12/128 > 96/25. Reverse the walk if it starts upper. Repeated vertices are allowed in this contradiction.

This excludes cycles of alternating colors, including two loops connected by a path. Without loops each nontrivial component is a path of k ≤ 3 edges, contributing 2k ordered entries on k+1 vertices. With one loop, traverse the path to the loop and back through the loop, giving 2k+1 < 4 steps and at most one ordinary edge. Either count is at most 3/2 times the vertex count. Charge the entire component once. Summing yields |R| ≤ D.

## Worked refreshed lattice

At n = 900, Q = 1024, D = 91, the constant is 484/3 and W = 254.

| Offset s | Ordered boundary entries | Distinct vertices | Largest component | Digit sum | R |
|---:|---:|---:|---:|---:|---:|
| 0 | 18 | 17 | 3 | 274/3 | 4/3 |
| 1 | 17 | 17 | 2 | 287/3 | −3 |
| 2 | 2 | 2 | 2 | 92 | 2/3 |

The full population at 900 actually reaches four vertices in one component. At 5000 the refreshed aligned offset 2 has 28 incidences on 28 vertices and R = −2. The [script](path76_check.py) uses the prior certified log intervals, checks grid membership, evaluates averages by rational interval lengths and compares the total against direct integer products. See [all 24 cases](path76.csv).

[Lean](BoundaryPath.lean) and [Nucleus replay](BoundaryPath.log) verify the power inequality, walk contradiction, component arithmetic, partial-cell and aggregate budgets, vanishing algebra and conditional transfer. The log and graph reductions and projection are hand arguments. The remaining estimate is |4M²/3 + Σ(T_j−T_{j+1})| = O(n). This differs from the original by a controlled error and is still equivalent at linear scale. The bulk is an ordered form, with no independent matching claim for its terms. No original bound, principal window, RH or GRH is assumed.
