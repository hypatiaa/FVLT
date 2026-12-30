# Small-product Ramanujan interference

**Finding.** On all but O(n log n) early pairs the full grid vanishes and its nonprincipal complement returns coefficient −1. Thus taking absolute values after this interference still costs at least a constant times n². The signed bound remains open. This is a limitation of this particular conductor sum, with no principal-window estimate, RH or GRH assumed.

[Lean](SmallGrid.lean) · [Nucleus replay](SmallGrid.log) · [Cases](grid.csv) · [Reproduction](grid_check.py) · [Large-product comparison](Transverse.md)

## Population and measurement

For n ≥ 4 use H = floor(√3 n), N = 2H, Q the smallest power of two exceeding H−n and at least four. V consists of the D squarefree integers coprime to six in (n,H]. Take each unordered pair a < b in V once, excluding Q dividing a+b. Its contribution to L is

    x = 2 μ(a)μ(b) (1 + [3n² < 2ab ≤ 4n²]).

This counts the two orders algebraically. No site is claimed as matching credit. For the two independent sign comparisons put

    t = max(v₂(b−a),v₂(b+a)) − 2
    s = max(v₃(b−a),v₃(b+a)) − 1
    M = (4·2^t)(3·3^s).

Both indices are nonnegative. Each prime has its own sign of agreement. This includes both the same and the opposite orientations from the transverse test. We sum characters even separately at 2 and 3. Globally even characters odd on both axes are outside this test.

At level i the even-character projector on the ratio b/a modulo 4·2^i has unnormalized value P₂(i) = 2^i [i≤t]. At level j modulo 3·3^j the value is P₃(j) = 3^j [j≤s]. This follows by orthogonality on units modulo sign, of orders 2^i and 3^j respectively. Equivalently the quotient groups are cyclic. Use 5 on the first axis and 4 on the second. On the second axis v₃(4^(3^j)−1) = j+1 by cubing, since 1+y+y² has valuation one for y ≡ 1 mod 3. See the [dyadic derivation](ConductorFold.md). Subtract the preceding projector, taking the value before level zero as zero. These differences d₂(i), d₃(j) are the prime-power Ramanujan shell sums in the respective cyclic coordinates. Inflation preserves each old character exactly once.

## Two cutoffs

The level-product sum K is the sum of d₂(i)d₃(j) over 12·2^i·3^j ≤ N. The exact-conductor version uses the same factors except that a level-zero factor is replaced by 1. This adds some pure-axis terms. Neither sum repeats characters over larger containing moduli.

**Interior.** If 6M ≤ N, the entire active rectangle through (t+1,s+1) fits under either cutoff. Subsequent differences vanish. Each axis telescopes to zero. Therefore K = 0, and removing the joint principal character gives K−1 = −1. This is exact even for the smaller-product mixed orientations. If retaining only positive levels on both axes, the same complete rectangle instead gives (−1)(−1) = 1.

**Boundary count.** If 6M > N, fix a and p = 4·2^t ≤ 2H. Let r be the least power of three ≥ 3 with pr > N/6. It divides 3·3^s. The second site lies in one of at most four CRT residue classes modulo pr by the two signs. Since pr > H/3, each class contains at most three positive representatives through H. There are O(log n) choices for p per site. This bounds the number of boundary pairs by O(D log n), regardless of their weights. Some boundary coefficients can still vanish.

The [population argument](Transverse.md) gives D of order n and at least D(D−2)/2 early edges. Thus the interior contains quadratically many edges. On every one, |x(K−1)| = |x| ≥ 2. Even deleting a single global matching can remove only D/2 edges. This lower bound concerns the **sum of absolute values**. It supplies no lower bound on the absolute value of the signed sum.

## What must cancel

    S = Σ xK       C = Σ x(K−1)        S−C = L.

On the interior, S sees nothing and C carries the negative of the original signed contribution. On the boundary both can be large. A bound on the number of boundary pairs gives no bound of the required size on their weighted sum. The prior matching bound also implies that removing any one endpoint-disjoint selection changes the absolute size of L by at most 2D. There is no independent matching allowance per family.

At n = 900, 19,261 of 20,078 edges are interior. Their signed total is −100 and the rest contribute +104. The level cutoff gives S = −12,264 and C = −12,268. The exact conductor cutoff gives −11,292 and −11,296. Each difference is 4. At n = 10,000, the interior gives −1,048 and the rest −318. The signs need not oppose.

Run python grid_check.py beside fold.csv. The script checks both cutoffs, uses a second triadic telescoping calculation for the level grid, and checks L directly against earlier records and an independent prefix evaluator. For each row the evaluator uses the Möbius prefix difference at floor(2n²/a) and floor(3n²/(2a)), clipped to H, then removes the diagonal and the possible late reflection. A linear number of operations after sieving says nothing about the size of the answer.

Lean proves the scalar shell laws, level cutoff criterion, complementary weight, absolute lower bound on a supplied interior set, signed subtraction and conditional matching transfer. The identification with the arithmetic characters, exact-conductor extension and counting argument are hand derivations. Numerical records are separate. The outstanding task is a signed estimate linking the interior and boundary with the actual Möbius weights.
