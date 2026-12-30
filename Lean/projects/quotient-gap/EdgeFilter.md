# Four multiplier rectangles and the signed phase boundary

[Previous construction and grid error](CrossSquare.md) · [Lean](EdgeFilter.lean) · [Nucleus replay](EdgeFilter.log) · [Integer checks](edge_check.py) · [Cases](edge.csv)

**Result.** We can pay for every interaction touching a selected site at linear cost for fixed signed prefix height. We can also minimize the number of sites left under that constraint. A uniform estimate for their signed quadratic form remains open. The argument uses no principal-window estimate, RH or GRH.

## Sites and the four rectangles

Use the preceding definitions for n ≥ 6. V consists of the squarefree sites coprime to six in (n, floor(√3 n)], D = #V, f(a) = μ(a). L sums over ordered distinct sites with Q not dividing a+b, Q the least power of two ≥ 4 exceeding floor(√3 n)−n. The kernel is 1 + [3n² < 2ab ≤ 4n²].

Take any common subset of the eligible cofactors x from CrossSquare, retaining its band, coprimality, squarefree and residue tests. For each x pair

    95x ↔ 97x      and      119x ↔ 127x.

These are opposite Möbius readings. All sites are distinct by the disjoint multiplier ranges. Among the four rectangle types (85,119), (95,133), (97,115), (91,127), each edge over the chosen cofactors meets exactly one selected column. This is a selection of sites. We never also spend the earlier equal-cofactor matching. The pairs used to select sites need not themselves pass the early edge test. We apply the early exclusion globally below.

More generally any opposite pair can be written (ax,bx) by taking x to be its gcd. The factors a,b,x are pairwise coprime and squarefree and μ(a) = −μ(b). This enlarges the permitted multipliers. It does not imply these new pairs sit in the original four rectangles.

## Accounting for every changed interaction

Set g to zero on paired sites and f elsewhere, r=f−g, m=#supp(g). Write h for the largest absolute prefix sum of r in increasing site order. Its total is zero. For either the sharp full kernel or its log grid version write F for the corresponding full ordered form including the diagonal. Each row of K is a constant one plus an upper prefix indicator minus a lower prefix indicator. By symmetry,

    F(f)−F(g) = Σ_a (f(a)+g(a)) B(a),
    B(a) = Σ_b K(a,b) r(b) = prefix_r(upper(a)) − prefix_r(lower(a)).

This identity includes all interactions between selected and unselected sites. Every ordered entry has its original coefficient after summation. A selected site has one partner only. The formula assigns no matching capacity to repeated row appearances. Since |B| ≤ 2h,

    |F(f)−F(g)| ≤ 4hD,
    2|F(f)−F(g)| ≤ D+3m+Σ_a B(a)².

The second inequality uses twice a product bounded by the sum of squares. It permits occasional large boundary readings. For the sharp kernel removing diagonals and late reflections costs at most 4D since each row has at most one of each. For the grid, CrossSquare gives |L−F(f)| ≤ 12D. Thus

    ||L|−|F(g)|| ≤ 12D + min(4hD, (D+3m+Σ B²)/2).

For fixed h, the two linear bounds are equivalent. A sufficient condition is m = O(√n) since |F(g)| ≤ 2m². The count alone may be wasteful.

## Where the phase goes

For the grid set N=4n, t(a)=floor(n log(a/n)), u=floor(n log(3/2)), v=floor(n log 2). At frequency k write z=exp(2πik/N), Z_f=Σ f(a) z^t(a), and

    N c_k = N [k=0] + Σ_{u<j≤v} z^(−j).
    F(f) = Σ_k c_k Z_f².

Orient each pair from smaller to larger. Let Y be the sum over pairs (a,b) of f(a) times the powers z^j from t(a) through t(b)−1. Its coefficients are the signed paired prefixes. Telescoping gives

    Z_f−Z_g = (1−z)Y,      (z−1)N c_k = z^(−u)−z^(−v),
    N c_k (Z_f²−Z_g²) = (z^(−v)−z^(−u)) Y (Z_f+Z_g).

This works at k=0 too. The total reading survives unchanged. The complex square retains rotation direction. Replacing it with a magnitude square would measure a difference of ticks instead of their sum.

## Optimal selection for integer h ≥ 0

Scan f in order with a stack of at most h pending sites of a single sign. On the opposite sign pop and pair. Otherwise push if possible and skip on overflow. At the end leave pending sites unpaired. At any cut, the sites still pending there that will eventually be paired form a subset of the stack at that cut. All have one sign, so the final paired prefix has magnitude at most h.

Let s be the signed stack size and c the overflow count, initially zero. At reading w put s' = clip(s+w,−h,h) and add |s+w−s'| to c. The final unmatched count is c+|s|. For any rival let v be its paired prefix and d its deletion count. Its next increment u is w or zero, with |v+u| ≤ h. The invariant c+|s−v| ≤ d follows because

    |s+w−s'|+|s'−(v+u)| = |s+w−(v+u)| ≤ |s−v|+|w−u|.

The rival ends at zero. This proves minimality even against crossing pairs. For the Lean recurrence, extend paths by zero increments past the last site. Minimal count need not minimize the quadratic residual.

## Tests and limits

The following rows use unrestricted opposite pairs at height four. G is the remaining grid form F(g).

|n|D|pairs|m|L|F(f)|G|
|---:|---:|---:|---:|---:|---:|---:|
|900|201|87|27|4|234|102|
|10000|2222|1002|218|−1366|1312|1512|
|50000|11118|4993|1132|−7790|6018|6934|
|100000|22254|9909|2436|−11972|15713|14339|
|200000|44511|19746|5019|−59926|−4231|−3245|

The columns run selects all eligible cofactors. At 10000 there are none. The seeded run greedily retains cofactors whose running μ sum stays in [0,2] or [−2,0], choosing the longer list. Within each two-column block the paired prefix is a partial sum or the final sum minus a partial sum, hence bounded by two. A separate height-two stack on the remaining sites gives total height at most four. At 200000 the columns alone supply 12 pairs, the seeded union 17800. The free run removes the height restriction and leaves 81 sites there but reaches height 154.

Run python -B edge_check.py alongside cross_check.py and grid_check.py. The script checks distinctness, signs, both inequalities and the exact form difference. It compares with dynamic programming at the two smallest sizes for heights 1,4,16. Selected complex modes at 900 are floating diagnostics. Lean checks the multiplier signs, phase algebra, symmetric accounting, conditional bounds and recurrence lower bound. The stack realization, grid application and numerical tests are separate arguments. No uniform residual estimate follows from the samples.
