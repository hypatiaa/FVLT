# A sharp cube-root threshold for a weakened multiplication law

[Finite Lean lemmas](CubeCut.lean) · [Nucleus replay](CubeCut.log) · [Integer example](cube187.py) · [Signed return](SignedReturn.md) · [Common row](CommonRow.md)

**Hand result.** Keeping every prime sign, the exact total mass, the common row to linear error and all the inverse-logarithmic profiles of SignedReturn still permits either sign at almost quadratic size if only sufficiently small prime multiplications are enforced. This is a counterexample to an inference from those data, not to cancellation for Möbius.

## Precise class

Put r=√3, I=(n,rn], z the indicator of coprimality with six, f=μz and K(x,y)=1+1{3n²<2xy≤4n²}. Let B be the ordered K form on I, W(g)=B(g,g) and P(g)=B(g,1) on all integer sites in I. The comparison functions may depend on n. Require |g|=|f| globally, g(1)=1, g(p)=f(p) at every prime, and

    g(pd)=−g(d) whenever p≤T is a prime above 3 and p does not divide d.

Require agreement below I and also that g and f sum to exactly the same total on I. These conditions do not impose full multiplicativity.

* At T≥(rn)^(1/3), these requirements force g=f on I.
* For every fixed 0<c<r^(1/3) take T=c n^(1/3). For all sufficiently large n there are controls agreeing below I with |P(g)−P(f)|=O(n) and opposite signs of W(g), each of magnitude ≫_c n² exp(−2√log n). This exceeds every fixed-power target eventually.

For the upper statement a squarefree site with at least three primes must contain a prime p≤T. Its cofactor is below I since p≥5. Thus the flip forces its true sign. The only possible changes left are semiprimes, all originally positive. Equality of totals prohibits even one such change.

## The lower construction

Fix max(1.65,c³)<t<u<r. The kernel row at x/n=s has value n h(s)+O(1), where

    h(s)=r−1+min(r,2/s)−max(1,1.5/s).

Use three small fixed disjoint open intervals around the centers t, u, and l. For the positive test take l=1.30. For the negative test choose 2/u<l<2/t. Then 2/r<l<1.213 in the negative test. In both cases h(l)>h(t)>h(u), since h on the high intervals is r−2+2/s and at l it is r−1+0.5/l. All comparisons are strict so choose the intervals small enough to preserve them, t>c³, and the following kernel table. Rows and columns are ordered t,l,u. After subtracting the constant one the only nonzero entries are

    positive test     (l,l)
    negative test     (l,t) and (t,l).

Indeed the high-high products exceed 2. In the positive test both high-low products exceed 2 and l² is in the strip. In the negative test l²<1.5 and 1.5<lt<2<lu.

Take m=floor(n exp(−√log n)). In the t interval choose m distinct products of three distinct primes above T. In each of the other two choose m distinct products of two distinct primes above T. All prime factors can be taken below 2√n. To see availability, choose disjoint small constant-factor prime intervals around the appropriate cube or square root of the center times n^(1/3) or n^(1/2) respectively. Choose their product interval inside the target interval after scaling by n. The ordinary prime number theorem and unique factorization give ≫_c n/log³ n or ≫_c n/log² n choices, respectively. These exceed m eventually.

Flip all m triprimes to +1. Flip b semiprimes near l and m−b near u to −1. The total change is zero. Start with b=0 and switch one semiprime at a time from u to l until the row change becomes nonpositive. Each step reduces the row change by an amount between positive constant multiples of n, because the row ranges are separated. The two extreme changes have opposite signs and magnitude ≫_c mn. Thus both b and m−b are ≫_c m, and the final error is O(n). To extend globally, flip exactly integers whose part remaining after removing all prime factors ≤T is a selected site. This preserves each required flip and affects no other site up through rn. It is at multiplication of large primes that the true Möbius law fails.

## Why the signed residual can take either sign

Write d=g−f. The constant part of B(d,d) vanishes. The two tables give exactly +4b² and −8mb, respectively. The cross term must still be charged. By the [unconditional Mertens bound](https://arxiv.org/abs/2208.06141) as applied in [SignedReturn](SignedReturn.md), every full f row is O(n exp(−a V)) with a>0 and V=(log n)^(3/5)/(log log n)^(1/5). Therefore

    |W(f)|+2|B(f,d)| ≪ (n²+nm) exp(−a V) = o(m²).

Here V/√log n tends to infinity. No fixed saving for f has been assumed. The exact expansion W(g)=W(f)+2B(f,d)+B(d,d) proves the claim. No endpoint is flipped twice. All ordered products are evaluated algebraically without claiming disjoint matching credits.

The common square P(g)²/B(1,1) changes by O(n) because the denominator is ≍n² and both rows are O(n²). In fact each common square is o(m²) by the same f row estimate. Thus the ambiguity survives centering. Only the smaller-prime population H of SignedReturn is changed. On every interval its signed mass changes by at most 4m, and each bilinear block changes by O(nm), smaller than n/log^A n and n²/log^A n respectively for every fixed A. The same holds for the centered blocks by expanding the projection. In particular all the inverse-logarithmic asymptotics survive, though the stronger exponential Mertens rate is not asserted for the controls. The pointwise polynomial approximation of SignedArc still costs at most 2. These comparison functions do not satisfy the full Dirichlet inverse identity. No OneProduct transfer for them is assumed.

## Checks and limitation

At n=10^12, T=11500, t=1.66, u=1.72 the script selected m=941 as a finite illustration, using a different sample size from the asymptotic construction. It checked primality by a sieve, cluster membership, all pairs of modified sites, signed totals and exact row change.

| Test | b | P(g)−P(f) | B(d,d) |
|---|---:|---:|---:|
| positive | 177 | −241466898978 | 125316 |
| negative | 151 | −160237239374 | −1136728 |

No full W(g) was computed at this scale. Nucleus Lean and leanchecker verified the three-factor inequality, finite one-sided rigidity, constant cancellation, block expansion, crossing bound and two sign implications. The prime supply, construction, asymptotic bounds and application to the control class are hand arguments.

The threshold is for identification under the stated assumptions, including the fixed lower population. Identification still does not estimate W(f). A productive transfer must use the exact large-prime multiplication relation or another hypothesis violated by the controls. The full-sum fixed power saving remains open.
