# A zero-mode transfer with disjoint auxiliary pairs

[Lean](ZeroPair.lean) · [Nucleus replay](ZeroPair.log) · [Worked lattice](pair137.py) · [Reference grid](CenterGrid.md) · [Signed controls](OddJoint.md)

**Hand result.** On S, the integers prime to six in (n,√3 n], take any integer signal g of magnitude at most one supported on the squarefree sites. Write K(a,b)=1+[3n²<2ab<4n²], B the resulting ordered bilinear form, and W(g)=B(g,g). For all sufficiently large n there is an explicit bounded integer h on S such that

    h agrees with g at all squarefree sites,    Σh=0,
    |W(h)−W(g)| ≤ 220000 n.

For the actual Möbius signal the same algorithm eventually gives values in {−1,0,1} and error o(n) by qualitative prime number theory. No estimate of W(g) is an input. The output is an auxiliary signal, not a new Möbius population. The added terms cannot be used as physical matching partners.

## Construction

Only use multiples of 25 in S for the following disjoint intervals, scaled by n.

    L (1,1.04]     A (1.05,1.09]   B (1.26,1.30]
    C (1.10,1.15]  D (1.45,1.50]

These sites are residues 25 and 125 modulo 150, so each interval has at least n/1875−2 sites. Let M=Σg and m=|M|≤n. Spread −M with one sign as evenly as possible on L, using successive floors of −Mj/card(L). Call this vector b. Its entries have magnitude at most 10000 for large n. The baseline h₀=g+b has zero total. Compute

    Δ=2B(g,b)+W(b)=−M²+2 Σ_{a,b'} g(a)b(b') [3n²<2ab'<4n²].

Thus |Δ|≤6nm, even using only the trivial bound on K. No original-original sum is needed. If Δ=0 stop.

If Δ<0 use the A,B pair. Among these sites only B times B enters the strip, giving self-form t² for opposite masses t and −t. If Δ>0 use C,D instead. Only cross-products enter, giving −2t². The interval assertions follow by multiplying extremal endpoints. The same two signs that obstruct universal positivity in OddJoint now allow an adjustment in either direction.

Use T equal to the smaller block size, and the least positive integer H with (HT)²≥|Δ|. Thus H≤10000 for all sufficiently large n. Take the first j sites in each block in increasing order and assign +H and −H respectively, or reverse both. Write v_j for this addition. Choose a common orientation so 2B(h₀,v_T) has the desired weak sign. Reversing both signs keeps the self-form fixed. The sequence

    Δ + 2B(h₀,v_j) + W(v_j)

therefore reaches zero or crosses it by T. Stop at the first crossing, retaining only this prefix. The original sites remain untouched. No auxiliary site occurs twice in the final vector. Candidate prefixes are alternative tests, not additional occupied endpoints.

Before the final step the absolute mass is at most 2n+2HT≤10n, since HT≤√(6nm)+T. The mixed jump costs at most 20nH because two K columns differ by at most one at every site. The new pair's self-form costs at most 2H². Hence the first crossing misses by at most 22nH. The construction and its application to the ranked clock are hand arguments. Lean checks the interval inequalities, response algebra, sign brackets, finite crossing, perturbation and scalar transfers.

## Refinement for actual arithmetic

For μ restricted to sites prime to six, [qualitative Mertens cancellation](RatioCycle.md) gives M=o(n) and uniformly o(n) on every subinterval by subtracting prefixes. Thus H=1 eventually, the L entries are signed units or zero, and the total absolute mass of the auxiliary entries is o(n) because HT≤√(6nm)+T alone can be sharpened for the stopping path: use only T' = ceil(√|Δ|) pairs and orient at T' instead. For clarity, this last shortening is a variant of the full-path implementation. For the full path, each prefix has mixed contribution o(n) times its length since each column against g is a full sum plus an interval sum, and b has mass o(n). At any fixed positive fraction of n pairs within the available range the quadratic term therefore dominates. The first crossing occurs after o(n) pairs in either version. Each final jump is then o(n) by the same row estimate. This uses no principal-window estimate, RH, GRH or original linear bound.

## What remains

Use the [ranked clock](OrientedClock.md) on S. The constant coefficient of h vanishes and the nonconstant mask is supported on conductors 3·2^j. Its high-frequency tail costs at most 3/2 times Σh², hence O(n). The remaining signed low-frequency sum for this particular h is equivalent at linear scale to the original target. The [candidate Weil formulation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) retains a mass square. The test here moves that cost into the signed modes. A zero mean alone cannot pay it: take opposite unit weights on equally many A and B sites and zero elsewhere for a quadratic control.

## Worked check

    n       M   initial Δ   H   added sites    W(g)    W(h)
    10000   8          20   1        10        1346    1340
    20000 −38       −2502   5        20        4796    4809
    30000 −23        −123   1        40        3245    3306
    50000 −50       −5410   3        42        6215    6793
    100000 60       −8674   2        80       15929   16475
    200000 −81     −31755   2       179       −4276   −3627

Integer checks compare the two full forms only after selection. Through n=30000 floating DFT checks recover both totals. At n=10000 the DC contribution falls from 256/3 to zero. The last three conductors (3·2^12, 3·2^13, 3·2^14) change from (1082.5, −37.125, 215.5) to (1248.5, −146.625, 213.5). The large opposing changes show why the joint sum matters. Conductor size is distinct from frequency location.
