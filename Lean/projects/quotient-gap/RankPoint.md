# Pointwise rank gain and a prime-preserving control

[TreePen](TreePen.md) · [GridPen](GridPen.md) · [GapMean](GapMean.md) · [Lean](RankPoint.lean) · [Replay](RankPoint.log) · [Audit](rank240.py) · [Data](rank240.csv)

**Hand results.** For the actual restricted Möbius walk the weighted rank budget Q of TreePen satisfies

    Q ≪ X exp(−2λ) + X^(1039/1200) ≪ X exp(−2λ),   λ=(log X)^(1/6).

This improves the previous coefficient 1 to 2 in this particular exponential. It leaves the power of X unchanged. A separate family of walks on the exact same supported sites satisfies both interval error envelopes used here and in GapMean, even with prime multiplication enforced for a growing set of primes. It attains p(h)h of order X exp(−λ/2). Thus these inputs alone cannot improve the reset rate. This is a limitation on a transfer, not a counterexample to Möbius cancellation.

## Actual arithmetic

Use integer X large, band (X,floor(√3 X)], N sites including zeros, h=ceil(cuberoot X), H the largest power of two ≤h², K=ceil(N/h²). Keep μ(n) on integers coprime to six, zero elsewhere. Pad to full H blocks. Let C be the sum of absolute H-block displacements. At depth k with half-width L=H/2^(k+1)≥h/8 take B_k to be the sum of the largest K reversals (|a|+|b|−|a+b|)/2 formed from adjacent child sums. Write

    w_k=2^floor(k/4),    Q=(C²+Σ w_k B_k²)/(KH).

Apply [Ramachandra (10), pp. 315–316](https://doi.org/10.4064/aa-31-4-313-324) as in [GridPen](GridPen.md), now pointwise instead of mean square. [Scan](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2) SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0. The principal character modulo 12 gives reciprocal L-series coefficients equal to our signal. The local contour vanishes by regularity at 1. The other three fixed characters work as well by GridPen, so the bound holds on each original pen exp(π i j n/6) by finite expansion. Use B=12/5 and ε=1/150, hence φ=0.59. For each clipped interval of width at most L in the band, the absolute sum is

    ≪ L A + min(L,U),     A=exp(−λ),    U=X^0.59.

Use the trivial length bound as well as (10), starting at the actual left endpoint. Empty cuts cost zero. Each reversal is bounded by the smaller child magnitude, and C has at most 2K terms. Consequently

    Q ≪ (K/H) [H² A² + U² + Σ_k w_k (L² A² + min(L,U)²)].

Group four depths at a time. In group i the weight is 2^i and L≤H/16^i. The L² series costs O(H²) by ratio 1/128. Put n=ceil(log base 16 of H/U), positive for large X. Before group n the clipped series costs O(2^n U²). Starting at n the first group is at most 4·2^n U² and the geometric majorant has ratio 1/128. Since (2^n)^4 U≤16H, the total including U² is O(H^(1/4)U^(7/4)). Thus the second charge is O(K H^(−3/4) U^(7/4)), giving the displayed exponent. This uses no stopping assumptions, principal window, original bound, RH or GRH.

TreePen requires Q≪K as a sufficient condition for p(h)h²≪N. The new bound gives C and the sum of B_k at most O(X exp(−λ)) by weighted Cauchy, still larger than Kh. The threshold sum after division by K need not fit h/4. Applying the rate directly to the reset count would skip this cost.

## A control with growing prime coverage

For each X separately take Y=floor(λ/4), R the product of primes from 5 through Y, and D=ceil(exp(λ/2)). We use large enough X for Y≥5. Write τ=2^(number of primes in R)≤2^Y. On all squarefree integers coprime to six in the band prescribe

    g(n)=μ(d) σ(a),    d=gcd(n,R),    a=n/d.

Elsewhere in the band set g=0. The signs σ are on the R-free parents. This prescription extends consistently to all positive integers with the same support rule by choosing unused parent signs freely (take σ(1)=1). Thus for every prime p dividing R, g(pn)=−g(n) when p does not divide n, and g(pn)=0 otherwise. It enforces all sibling relations for these primes simultaneously. The interval claims concern only the chosen band. These walks need not agree between X values and they do not impose the Möbius inverse or unrestricted multiplicativity.

Partition the band into full blocks of length D and one possible remainder. Use every other full block. Mark one squarefree integer congruent to 1 modulo 12 and coprime to R in each selected block where one exists. There are ≫X/D marks, separated by at least D. To verify the count, inclusion-exclusion gives at least

    (D/12) ∏_{p|R}(1−1/p) − τ

candidates per full block before excluding large squares. The product is ≥1/√Y by multiplying (1−1/n)²≥(n−2)/n over odd n from 3 through Y and telescoping. The error τ=o(D/√Y), so each such block has ≥D/(24√Y) candidates. Multiples of squares of primes above Y occupy at most O(X/Y+√X) sites in total by summing N/j²+1 through √(2X). Thus o(X/D) blocks can lose every candidate. Each mark is its own parent, with no other child in this band because every nonidentity multiplier is ≥5.

Assign the marked parents in ordered groups of 3h, all positive then all negative and so on. On all other relevant parents alternate signs separately in increasing parent order within each unit residue modulo 12. For any interval of W steps inside the band and any of the twelve rotations, each fixed d and parent residue contributes at most one in magnitude from unmarked parents. Indeed the preimage under multiplication by d is an interval, the phase is constant on that residue and the unmarked parents form a consecutive section of their ordered list. The total filler is bounded by 4τ. The marks have constant phase and form a consecutive section of a triangular walk of height 3h. Hence

    |interval reading| ≤ 4τ + min(3h, 1+W/D).

This also bounds all four fixed character twists. In particular the pointwise error is O(X^0.59) and the squared magnitude is O(X^0.34 + W² exp(−λ)), even before averaging starts. Here τ=X^o(1). The control mimics these numerical envelopes, not the Dirichlet series used to prove them.

Each complete group of marks forces a reset in the disjoint steps after the preceding group through the current last mark. Its absolute displacement is ≥3h−4τ>2h. Without a reset the two residual heights would both have magnitude <h. Conversely any completed run of length W requires h≤4τ+1+W/D, so W≥Dh/2 for large X. This proves

    p(h)h ≍ X/D ≍ X exp(−λ/2).

In particular p(h)h²/X diverges for this family. No endpoint is spent twice. The same pointwise transfer bounds Q for these controls, so that upper bound cannot substitute for Q≪K. This statement tests (10) and (11) with their printed exponential rates. It makes no claim about the stronger version mentioned in Remark 4.

## Exact checks and next test

Run python rank240.py. For h=16,32,64,128 it compares actual and sign-permuted walks to controls with R=35 and 385. The D=12 variant uses the alternating-block construction, the D=2 diagnostic instead marks every second parent in the most populated unit class inside the band. These are illustrative parameters. Repeated actual and shuffle rows are shared baselines. Divide rankNumerator by KH. The audit checks exact support, every within-band sibling pair, and forced resets for full groups when h>4τ. At X=2097152 and R=385 there are 29510 sibling pairs. Actual and both controls have zero violations, shuffle has 14805. The D=12 and D=2 controls give 282 and 284 resets respectively versus 26 for the actual walk.

Sixteen Nucleus declarations verify scalar clipping, weighted charges, geometric sums, exponents, reset inequalities, elementary density bounds and sibling algebra. The analytic input, assembly and control construction are hand arguments. Next test prime constraints that join distinct R-free parents at the actual excursion scale. The construction singles out the freedom to orient those parents, even when all smaller prime actions are enforced. Independent square-root cancellation remains open.
