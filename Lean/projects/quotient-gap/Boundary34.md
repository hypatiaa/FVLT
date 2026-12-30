# Exchange symmetry at the moving reciprocal boundaries

[Lean](Boundary34.lean) · [Integer experiment](bdy_check.py) · [Cases](bdy.csv)

Take V to be the D squarefree integers coprime to six in (n,H], H = floor(√3 n). Write P(s) for the sum of μ over sites up to s, T = P(H). Use the raw cuts

    L(a) = floor(3n²/(2a)),    R(a) = floor(2n²/a),
    X(a) = P(R(a)) − P(L(a)),    W = T² + Σ μ(a)X(a).

The strict lower and inclusive upper bounds select 3n² < 2ad ≤ 4n². The constant kernel contributes T², including its off-diagonal terms. Work with raw positions even though P is constant outside the band.

## A pair is a symmetry

Link a,b in V when |4a−3b| = 1. This is determinant one for 3/a and 4/b, so these fractions are Farey neighbors at order H when n ≥ 4. Their numerators come directly from writing the two positions as (n²/2)(3/a) and (n²/2)(4/b). These are different fractions from the earlier even-denominator mediants.

Each role determines the other because two solutions would differ by at most two after multiplication by three or four. A chain a → b → c would give 16a ≤ 9c+7, impossible since a ≥ n+1 and 4c ≤ 7n. Also a < b. Thus swapping the endpoints and fixing every unpaired site defines an involution. Every site is used once as a row. Inner prefix observations do not grant new matching capacity.

For a linked pair let u = μ(a), v = μ(b), X = X(a), Y = X(b). Then

    uX+vY = (u+v)(X+Y)/2 + (u−v)(X−Y)/2.

Exchange negates each mixed product. Like-symmetry products survive because two sign reversals multiply to a positive sign. The pair vanishes exactly when Y = −uvX. This concerns the strip contribution. The constant term remains separately in T².

At n = 900 the following rows illustrate the distinction.

| a,b | u,v | X,Y | L(a),R(b) | uX+vY |
|---|---|---|---|---:|
| 1009,1345 | −1,+1 | −6,−6 | 1204,1204 | 0 |
| 1135,1513 | +1,+1 | 7,−7 | 1070,1070 | 0 |
| 901,1201 | +1,−1 | −3,−8 | 1348,1348 | 5 |

Five of 52 pairs cancel, all with nonzero readings. The paired symmetric and antisymmetric totals are 16 and 63. Unpaired rows contribute 54, and T² = 121. This gives 254. Equality of the two cut positions alone does not give equality of the two interval sums.

## A linear budget for alignment

Earlier reciprocal-cut work established a determinant condition for coincident raw cuts. In the reverse direction every link obeys

    |3n²/(2a) − 2n²/b| = n²/(2ab) < 1/2.

Thus L(a) and R(b) coincide or differ by one. Set r = P(R(a)), l = P(L(b)), x = P(L(a)), y = P(R(b)). The exact contribution is

    u(r−x)+v(y−l) = u(r−l) + (v−u)(y−l) + u(y−x).

Sum these three terms over links to obtain A, B and E. Add C = Σ μ(d)X(d) on unpaired rows only. Since each prefix increment has magnitude at most one, |E| ≤ number of links ≤ D/2. Hence |W| = O(n) is equivalent to |T²+A+B+C| = O(n). For equal signs the difference term drops out. For opposite signs the main reading is u(r+l−2y). This is a second way to organize the same sum. Do not add it to the exchange decomposition above.

There are linearly many links for large n. Take a = 18t+1 in (n,5n/4] and b = 24t+1. Both are units modulo six and in the band. In an interval of length M for t, each prime p ≥ 5 rules out at most two residue classes modulo p². Excluding square divisors costs at most 2M Σ_{j≥5} j⁻² + O(√n) ≤ M/2 + O(√n). Thus a positive linear number survive, without any assumption on their relative Möbius signs.

## Limits of local alignment

Take J = V ∩ [1.31n,1.32n]. For every a in J and b in V,

    4a−3b ≥ n/25,    4b−3a ≥ n/25.

Indeed 15H ≤ 26n. Since ab ≤ 3n², the opposite real cut positions differ by at least n/150 in either orientation. The floor gap exceeds n/150−1. For n > 25 no determinant-one link touches J. Even a raw-cut tolerance o(n) eventually misses every such site.

The interval contains linearly many sites. From its length L take L/3 + O(1) units modulo six, then discard at most L/4 + O(√n) multiples of squares j² for j ≥ 5. Every internal product lies in the strip. The full internal contribution, including the constant kernel, is exactly 2(Σ_{a∈J} μ(a))². It is already included in W. Interactions with the complement can compensate it. No independent lower bound on W follows.

## Test and open question

The integer experiment checks the involution, both decompositions and the error budget at thirteen cutoffs. Direct double sums cross-check all listed cases through 2000. At n = 1000000 the 55131 links include 39207 coincident cuts. The shift error is −47. The symmetric and antisymmetric paired totals are −36160 and −75316, the unpaired contribution is −6934 and the constant term is 3364. Their sum is −115046. The shift error is included in these channel totals.

Lean checks the determinant matching implications, involution under the stated rule, exchange identities, rational and integer spacing steps, unit error and sum bounds, scalar transfer, central separation and the internal square. The applications to the integer band, density counts and asymptotic deductions here are hand proofs. We have no uniform signed bound on the remaining combination. The analysis uses no principal window, RH or GRH.
