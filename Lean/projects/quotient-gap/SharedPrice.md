# Shared diversity, oriented area and opposite Möbius pairs

**Result.** Starting with the full Möbius band, arbitrary disjoint opposite-pair deletions do not satisfy a common linear remainder bound. This holds even with the same signed mass, number of surviving sites and multiset of removed distances in each of four alternatives. The undeleted sum and prescribed Vernier policies remain open. The argument assumes no bound for the original form, principal window, RH or GRH.

## The shared triangle price

[Bryant and Tupper](https://arxiv.org/abs/2612.34058) discuss normalized mean width in tensor geometry. For three points any scalar projection has range equal to half the sum of the three absolute pair differences. Averaging with the normalization that a segment costs its length gives the semiperimeter. This direct calculation is the only diversity property needed.

For one merge of the [signed path](GlobalSlope.md) let a,b,c be the lengths of u,v,u+v, let h=(a+b+c)/2 and let D be the clockwise determinant. Write x=h−a, y=h−b, z=h−c. Then

    D² = 4hxyz,    27 D² ≤ 4h⁴,    2W = Σ D.

The constant is sharp at an equilateral triangle. Exchanging u and v preserves all three lengths and reverses D. Consequently a bound Σ h² ≤ Cn on a legal merge tree would suffice, giving |W| ≤ Cn/√27. No such bound is assumed. Merge triangles are accounting devices. Each ordered interaction enters at its first common ancestor and the repeated appearances of an endpoint inside aggregate vectors do not provide extra matching credit.

## A four-way test on actual signs

For integer n use all squarefree a coprime to six with n<a≤√3 n. Let f(a)=μ(a), K(a,b)=1+[3n²<2ab≤4n²], W(g)=gᵀKg. For a squarefree t coprime to 6·5·17·19·79·101 with

    241/200 ≤ 95t/n ≤ 121/100

consider two possible pairs, each of length 6t.

|Choice|Sites|Signs relative to μ(t)|
|---|---|---|
|0|79t, 85t|−,+|
|1|95t, 101t|+,−|

Here 85=5·17 and 95=5·19. All four site bands are disjoint since each successive multiplier ratio exceeds 242/241, and all lie strictly inside the original population. Within any one band multiplication is injective. The selected endpoints are consequently distinct even across candidate pairs.

Across all t in this interval, K equals 1 on products involving any low site (79 or 85). Among high sites ordered as 95,101 its matrix of constant blocks is

    1 2
    2 2

Indeed 85·101·(1.21/95)² < 1.5 and 1.21² < 1.5, while 1.205²·101/95 > 1.5 and (1.21·101/95)² < 2. Thus any low pair has zero interaction with every candidate pair. Two high pairs contribute −μ(t)μ(s), including when t=s. These equalities concern pair against pair. An interaction with the rest of the population may be large.

Choose 2k such t with a common sign and split them into two disjoint batches of k. In each batch delete either all its low pairs or all its high pairs. Denote the resulting forms by W00,W10,W01,W11. For deleted vector R,

    W(f−R) = W(f) − 2 fᵀKR + RᵀKR.

The constant and every linear term cancel in the mixed difference. The four quadratic terms are 0, −k², −k², −4k² respectively. Hence

    W00 − W10 − W01 + W11 = −2k²,
    max |Wij| ≥ k²/2.

The four experiments are mutually exclusive. No endpoint is removed twice in any population. All individual pair prices agree between alternatives. The entire collection of merge-triangle prices need not agree. The signed identity forces at least one large remainder even when the background is completely unknown.

## Why k grows linearly

Put P=6·5·17·19·79·101. The t interval has length H=n/19000. Counting integers there coprime to P gives H φ(P)/P + O(P) by periods. For each prime p not dividing P, the count also divisible by p² is H φ(P)/(Pp²)+O(P) by applying the same argument after division by p². Only p≤√n can occur. Summing the errors costs O(P√n) with P fixed. The sum of 1/p² for omitted primes is at most Σ_{j≥5}1/j² ≤ 1/4. Thus a positive proportion survives. One of the two Möbius signs supplies at least half. Taking k as half that count rounded down gives k proportional to n for all sufficiently large n. This argument does not assume sign equidistribution.

In particular at least one alternative has quadratic magnitude. Its sum of squared triangle prices must also be at least √27 k²/2 for any tree representing that remainder. The total removed span in the construction is itself quadratic. This is consistent with the earlier [short-span analysis](FirstContact.md). The unresolved issue is which oriented interactions the prescribed policy actually permits. A useful sufficient test on a chosen route would bound the signed sum after combining opposite orientations, with all changes back to the full form accounted for separately.

## Evidence boundary

[Lean and kernel replay](SharedPrice.log) check the Heron polynomial, three-deficit estimate, sign reversal, merge identity, normalized product and span inequalities, pair algebra, mixed differences and conditional lower bound. The site selection, sieve, embedding into the full quadratic form and asymptotic conclusion are hand proofs. [Source](SharedPrice.lean).

[Reproduction](price_check.py) uses integer thresholds and computes all four forms directly. The [table](price.csv) records the sum of absolute determinants and the floating diversity bound for twice the full form. Rows with k=0 are vacuous for the swap test. At n=2,000,000 there are k=6 pairs per batch, and the four forms give −41062+34268+33256−26534=−72. These finite values check the identity, not its asymptotic growth. The FVLT multiscale signed-energy check on [1,−1,1,−1] gives zero at width two and four. That diagnostic does not contain the product kernel.
