# Local inheritance across Ω levels

[Lean](OmegaLocal.lean) · [Scout kernel replay](OmegaLocal.log) · [Exact matching and sweep](omegaLocal.py) · [Growth law](GrowthPen.md) · [Positivity costs](LiftCost.md)

**Result.** For any fixed integer radius R, disjoint opposite pairs within R change the signed form by O_R(n). The full linear bound therefore holds if and only if it holds for the unmatched population. An unsigned estimate on that population cannot finish the proof for fixed R. The uniform signed bound remains open.

## Which inheritance?

Take V to be squarefree a coprime to six with n<a≤√3 n. On V put g(a)=μ(a)=(−1)^Ω(a). For S⊆V let W(S) be the ordered quadratic form with kernel 1+[3n²<2ab≤4n²]. The two endpoints changing sign together preserve their product. Also a prime and its direct multiple cannot both belong to this narrow band. The test allows the more generous pairing of any two sites in adjacent Ω levels, even without a divisibility edge.

Match distinct sites in pairs of opposite signs with positive difference at most R. Use each site at most once. Let P be their union and U=V∖P. Put s(a)=g(a) at the lower endpoint of each pair, with upper endpoint mate(a). The matched prefix at an integer t is

    F(t) = sum of s(a) over a ≤ t < mate(a).

Completed pairs cancel. Distinct lower endpoints straddling t lie in (t−R,t], so |F(t)|≤R. For fixed b put l=floor(3n²/(2b)), u=floor(2n²/b). The entire matched row is z(b)=F(u)−F(l), since the constant term vanishes. The exact identity is

    W(V)−W(U) = Σ_{b∈V} g(b) z(b) + Σ_{b∈U} g(b) z(b).
    |W(V)−W(U)| ≤ price := Σ_{b∈V}|z(b)| + Σ_{b∈U}|z(b)| ≤ 2R(|V|+|U|).

This partitions ordered entries as P×V and U×P, using symmetry to write the latter. There is a single matching. Rows evaluate the same fixed vector and do not rematch any endpoint. The formula makes no claim that ordered interactions are themselves a matching.

## Why a fixed radius leaves linearly many sites

Hand proof for each fixed R≥1. Assign a distinct prime p_i>max(R,3) to each nonzero offset i in [−R,R]. Put Q=6 times the product of their squares. The Chinese remainder theorem gives a representative r≥R with r≡1 modulo 6 and r≡−i modulo each p_i². Then gcd(r,Q)=1. Every neighbor at offset i of a center r+kQ is divisible by p_i². This is the Guard hypothesis in Lean.

For all sufficiently large n there are M=(√3−1)n/Q+O(1) candidate centers in the band with k≥0. No prime dividing Q divides a center. For any other prime p, at most M/p²+1 centers have p² dividing them, since Q is invertible modulo p². It suffices to take p≤√(√3 n). Summing the reciprocal squares over all integers ≥2 costs at most 1/4+∫₂^∞ t⁻²dt=3/4. At least M/4−O(√n) squarefree centers remain. Thus |U|≥c_R n eventually, with c_R positive and no uniformity in R. Even allowing arbitrary Ω partners inside R cannot reach these sites. Bounding each remaining ordered entry absolutely costs at least |U|², since each kernel weight is at least one. This says nothing about the sign of their sum.

## Worked lattice

Exact integer computations. The script certifies maximum cardinality by an equal-size vertex cover. It verifies W by direct summation and a separate signed cut sweep. The split depends on the matching. No optimization of price is claimed.

    n     R     sites  pairs  unused   P×P   mixed  W(U)    W(V)   price
    900   24     201     89      23     63      62   129     254     551
    900   48     201     95      11    121      33   131     254    1051
    2000  24     447    205      37     73     158    21     252    1297
    5000  24    1117    503     111   −160    −290   −38    −488    3138
    5000  48    1117    532      53   −360    −236   108    −488    5280
    5000  5000  1117    556       5   −523      10    25    −488    9193

The last radius permits any distance in the band. A sufficient new target is a family of matchings with price + 2|U|² = O(n), since every kernel entry is at most two. For fixed radius the second term obstructs this route. Growing radii require an independent estimate on the joint signed cuts or on the residual itself. No original bound, principal window, RH or GRH is used.

Lean checks the sign algebra, finite crossing injection, cut and row estimates, conditional transfer, guarded progression obstruction, and cardinality consequences. The identification with the arithmetic form, progression construction and density count are hand arguments. The finite tables are Python checks.
