# Can higher conductors pay for the total square?

For the refreshed signed population g on n < a ≤ √3 n, let M = Σ g(a). The ordered product form uses the symmetric kernel 1 + [3n² < 2ab ≤ 4n²]. On the balanced clock of [MatchingArc](MatchingArc.md), the constant contribution is 4M²/3. The higher contribution sums the successive folded differences on d = 3, 6, 12, …, N, starting from the strip density 1/3. The clock and refresh are unchanged.

| n | Constant | Higher signed | W(g) | Selected score |
|---:|---:|---:|---:|---:|
| 400 | 400/3 | 50/3 | 150 | 3 |
| 900 | 484/3 | 278/3 | 254 | 1 |
| 2000 | 196/3 | 461/3 | 219 | 0 |
| 5000 | 100/3 | −1489/3 | −463 | −1 |

Thus a universal nonpositive higher contribution fails on the actual refreshed sites. The examples do not decide asymptotic compensation. The exact [audit](local74_check.py) independently convolves positive and negative address counts using integer polynomial multiplication with digit base greater than D². It checks the folded sum against direct edge enumeration. The [table](local74.csv) includes full and refreshed populations and controls with the refreshed support held fixed and signs made positive.

## A local selection rule

Pad to even D with one zero site if needed. The empty case has zero form. Write q for the diagonal and m for the average signed score of the D−1 round-robin matchings. Each unordered edge occurs once, since the two labels away from the fixed vertex have a unique midpoint modulo the odd D−1. Thus W = q + 2(D−1)m and |q| ≤ 2D.

The following hand construction never supplies m, W or the sign sum to the chooser. Each leaf has one matching and zero stored error. Recursively split the list into halves. At a merge let a,b denote child scores, x,y their stored errors, and u the right fraction of leaves.

1. Travel from the left matching to the right. To fix a desired pair (i,j) currently paired with c,d, replace (i,c),(j,d) by (i,j),(c,d). Already fixed edges survive. Every intermediate state uses each endpoint once. Accumulate only changes in edge scores, from 0 to b−a.
2. Aim for t = u(b−a) − ((1−u)x+uy). Choose the nearest visited increment z with earliest tie. Each jump has magnitude at most eight. Inside the endpoint interval a crossing gives error at most four. Outside, one endpoint is within four because the stored corrections have magnitude at most four.
3. Store z−t truncated toward zero to mesh 2^(−l) at height l, leaves at height zero. Its magnitude stays at most four. Return just the selected matching and stored correction.

For a child with score a and true leaf mean p, the unrecorded error is a−p−x. At the parent the unrecorded error equals the weighted average of the two child errors plus the truncation loss. Induction bounds its magnitude by 1−2^(−l), since both child heights are at most l−1. Hence the final score s satisfies |s−m| < 5, uniformly in depth. The final matching alone spends endpoints. The search evaluates overlapping alternatives and gives no disjointness across alternative histories. The selected matching does not claim to reproduce individual conductor totals.

The error allocation adapts the finite budget idea in [sum_conditions_le](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/IndependentConditions.lean#L134-L146). Convex averaging here permits a budget by height. No analytic theorem from that source enters the proof.

## Remaining arithmetic obligation

A uniform |s| ≤ C would imply |W| ≤ (2C+12)D. More generally it suffices to bound (D−1)|s| by O(n), which allows sparse populations. That weighted target is equivalent up to linear error to the original problem. Choosing without an explicit mean still uses information from all edges. With all active signs positive every perfect matching scores at least floor(active count/2), and the selected score at n = 5000 rises from −1 to 319. Geometry and rounding alone cannot force a constant. The next test needs a sign-specific bound for the actual matching, or another independent estimate for the combined bands.

[Lean](LocalRound.lean) and [Nucleus replay](LocalRound.log) cover the switch bound, crossing, convexity, steering, error recursion, final drift and conditional transfer. The combinatorial construction and tree induction above are hand arguments. The numerical cases are exact Python checks. No original cancellation bound, principal window, RH or GRH is assumed. Uniform cancellation remains open.
