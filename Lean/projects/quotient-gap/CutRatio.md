# Reduced distances across adjacent halves

[TurnCost](TurnCost.md) · [ParentMix](ParentMix.md) · [CrossHalf](CrossHalf.md) · [Lean](CutRatio.lean) · [Nucleus replay](CutRatio.log) · [Exact experiment](cut230.py) · [Data](cut230.csv)

**Uniform partial estimate.** A growing sector of cross products may be removed from the ranked reversal test with a summable error in depth. The coarsest widths permit only a bounded reduced distance in this result. The signed far estimate and coarse first moment remain open. No unconditional hit exponent changes.

## Reading a pair

As in TurnCost use the actual f=μ on sites coprime to six, zero otherwise, on (X,floor(√3 X)], with N steps. Let h=ceil(cuberoot X), H the largest power of two ≤ h² and K=ceil(N/h²). Pad the right edge with zeros to a multiple of H. At depth k each half has size L=H/2^(k+1) down to 1. Denote the cut by b and sums on (b−L,b], (b,b+L] by A,B.

Take each supported pair x≤b<y once and write m=gcd(x,y), x=mr, y=ms, t=s−r. The reduced ratio is s/r. Here s is an integer cofactor, not the pen parameter. Both sites are squarefree, so m is fresh relative to each cofactor and

    f(x) f(y) = μ(m)² μ(r) μ(s) = μ(r) μ(s).

In the two opposite pen orientations at parameter u the phase factor is exp(π i u(y−x))=exp(π i u m t). At u=0 the cross product is AB. The address t separates arithmetic distance from physical lag mt. Both r and s are odd so t is even. For t=2 they are necessarily 5 and 1 mod 6, respectively. A shared parent supplies no second matching capacity. These are products, not allocations of sites.

## A bounded cost at each cut

For fixed t write j=floor(b/m)−r. Then 0≤j<t and mt<2L. The integer (m−1)t+j lies in [0,2L) and identifies m,j, hence r,s,x,y. Consequently there are at most 2L such pairs per t. This handles incomplete cells without a special error term.

Put T=2·2^floor(k/2). Write AB=U+F, where U includes t≤T and F includes the remaining pairs, keeping their signs. At most T/2 positive even distances occur, hence

    |U| ≤ number of near pairs ≤ LT.

This improves on the full L² count when T is small relative to L. The same capacity holds for any subset of this sector and any unit phases. It does not depend on a sign law. The unweighted inequality below uses real sums at u=0.

## Passing to the reversal before ranking

Set z=|A+B|. The reversal d=(|A|+|B|−z)/2 satisfies d(d+z)=max(0,−AB). Define e≥0 by e(e+z)=max(0,−F), using the original z. This keeps the measured parent sum. It does not reconstruct that sum from the far pairs. For a test that discards z entirely one may instead upper bound e by sqrt(max(0,−F)), losing the reverse comparison.

    |d−e|² ≤ |d−e|(d+e+z) ≤ |U| ≤ LT
    sqrt(LT) ≤ h·2^(−k/4) ≤ h·(6/7)^k.

The first line uses contraction of the positive part. The second follows by substituting L,T. Thus for the sums D_k and E_k of the largest K values of d and e respectively, padding by zeros,

    |D_k−E_k| ≤ Kh (6/7)^k.

Take the maximizing set for each direction separately. Rankings need not coincide. Summed from any fixed j onward the cost is at most 7Kh(6/7)^j. Equivalently the corresponding cost in ranked mass times h is O(N), with no logarithm, since Kh²≤N+h². This is not an additive decomposition of actual hits.

## Exact remaining conditions

Let C be the sum of absolute H-block displacements. A sufficient hand test is C ≪ Kh and E_k ≤ A Kh ρ^k for some fixed A and 0<ρ<1 uniformly. Then D_k obeys the same type of estimate with rate max(ρ,6/7), so TurnCost gives p(h)h² ≪ N. The reverse implication between the two geometric envelopes follows from the same error estimate. The hit target alone does not force either envelope for general walks. In particular the removal does not prove decay.

More generally one needs only C plus finitely many early E_k to be O(Kh) and a tail sum of E_k at most Kh/8 from a fixed j with 7(6/7)^j ≤ 1/8. Then the D tail costs at most Kh/4 as required in TurnCost. The fixed early-depth multiplier in that argument still applies. Alternatively the clipped excess of d at threshold v+sqrt(LT) is bounded by that of e at v. A bound on C alone is still a substantial arithmetic assumption. No principal window, hit estimate, original bound, RH, GRH or random model enters the error estimate.

## Exact checks and limitations

Run python cut230.py with NumPy. The audit enumerates m and even t, requires gcd(r,t)=1, verifies sign removal on actual pairs, forms F by subtraction, and independently enumerates every supported pair at X=4096. The shuffled signs preserve support and total counts. All products are integers. The two rank columns report the top K exact d and top K **floors** of e, with floor loss less than K per nonempty level. Lost and gained count changes of strict positivity before flooring. The absolute columns sum magnitudes of cell totals.

At X=1000000, L=4096, t=2 the 18374 pairs give U summed over cuts of −2770, versus +30 after permutation. The actual sum of absolute cell readings is 2770. Removing U loses two of 46 positive reversals. At X=32768 the corresponding signed sum is +31. There is no uniform sign inference. At L=16 and X=1000000, T=32 removes all pairs, as dictated by the physical span.

Lean checks the address inequalities, code uniqueness, finite capacity transfer, sign algebra, positive-part identity and stability, fixed-set summation, clipping and scalar constants. The application to the Möbius function, reconstruction of pairs, ranking and multiscale transfer are hand arguments. Next examine large reduced spacings in the opposite mod-six channels with the common parent retained. A uniform estimate must still control signed contributions, particularly when L is comparable to H.
