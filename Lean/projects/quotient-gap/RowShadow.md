# How much of the row field can a change escape?

[Lean](RowShadow.lean) · [Nucleus replay](RowShadow.log) · [Exact script](shadow150.py) · [Local probes](CutProbe.md) · [Multiplicative construction](PrimeCube.md)

## Result and scope

For each fixed q=3·2^j with j≥1 and each fixed positive tolerance, there are arbitrarily large bands on which four multiplicative sign assignments agree on all but that fraction of the integer rows. They also agree on signed counts and first moments per zone per residue modulo q, hence on pen values and first derivatives at every earlier conductor. Yet their mixed response divided by n grows without bound. The arithmetic counting step is a hand application of an external theorem.

One assignment is actual μ. The other three change some large prime orientations. This rules out a common linear bound for this enlarged class based on those constraints. It leaves actual Möbius cancellation open. The exceptional rows are structured, not arbitrarily prescribed. A targeted measurement can distinguish the configurations.

## Row calculation

Use V of squarefree sites prime to six in (n,√3 n]. A row at integer b is Σ s(a)K(a,b) over a in V, where K is one plus the indicator of 3n² < 2ab ≤ 4n². W is the sum of rows at V weighted by their signs. Measure rows on every integer in the band, including those outside V.

For a zero-sum change supported on [a,a+h] with a≥n>0, only the following rows can detect it, for t=2n² or floor(3n²/2).

    floor(t/(a+h)) < b ≤ floor(t/a).

The width is at most 2h for each cutoff. For changes on two blocks of widths h,k, at most 4(h+k) rows can distinguish any of the four configurations. The mask follows from the two integer cutoffs and costs no second use of a matched site.

In the wide test use the [PrimeCube](PrimeCube.md) parameters with the middle step capped at 0.035n. All changes lie in (1.112,1.158] and (1.231,1.303] times n. For normalized interval (l,u] and normalized row y, the kernel is constant across that interval if uy≤1.5, ly≥2, or both ly≥1.5 and uy≤2. Intersecting the two tests guarantees unchanged rows in

    (1,1500/1303] ∪ [1500/1231,250/193] ∪ [375/278,2000/1303] ∪ [2000/1231,1000/579].

Both diagonal thresholds lie strictly inside these intervals. The support of the changes is also separated from the thresholds. Thus sufficiently short straddling probes keep both their endpoint signs and their readings.

## Shrink the omitted fraction

Take n=130N and e=floor(δN) for a fixed 0<δ≤1/10. Work with N sufficiently large for e≥1. Low and middle tops lie in (150N+e,150N+2e] and (169N+e,169N+2e]. Subtract distinct steps h,k in (6e,8e] divisible by q to form t,t−h,t−k,t−h−k. Each block fits within width 17e. The total row loss is at most 136e, against floor(√3 n)−n test rows. Choose δ small enough for the desired tolerance.

The identity 2·150·169=3·130² places the unshifted centers exactly at the lower product cut. Only top against top earns the bonus across blocks. Every other combination has a coordinate at least 4e below its center. All four sites of each exchange stay within a single diagonal zone. Low and middle groups are disjoint. The four signs are −,+,+,− for primes at the two ends and seven times primes in the middle. The second region can instead reverse that pattern. Each exchange flips all four by selecting their four underlying primes in the multiplicative twist of PrimeCube. Its single-visible-multiple argument applies since the boxes remain inside (1.11n,1.39n]. No site is used twice in a configuration. Both steps are multiples of q, so the common residue and equal sums of opposite corners preserve the two moments.

For completeness, the [prime-pattern counting argument](PrimeCube.md) uses [Tao and Teräväinen, Theorem 1.6](https://arxiv.org/pdf/2107.02158#page=5). Keep q and δ fixed. Choose two disjoint positive-width step subintervals and the same progressions for (t,h,k) modulo q and 49 as in PrimeCube. Dividing the two designated forms by seven leaves four integer affine forms with pairwise nonparallel gradients and bounded coefficients depending on q. The local factors are positive by the same residue check. The convex box still has volume of order N³, with constant depending on q and δ. Removing proper prime powers and greedily deleting groups sharing any selected site gives at least c(q,δ)n/log⁴ n disjoint groups per block for large N. Take m=k=floor(n/log⁵ n) groups per block, now using k for the second count.

By [ZoneCube](ZoneCube.lean), W(both)−W(low)−W(middle)+W(original)=±8mk. Thus any common bound is at least 2mk, superlinear. This proof uses no estimate on the original W, principal window, RH or GRH. One may take q=3·2^j and tolerance 1/j in successive stages, choosing increasing N sufficiently large at each stage. This gives a subsequence with growing depth and vanishing omitted fraction. It supplies no rate for a prescribed growing conductor. The sign assignments can change with N.

## Exact checks

Run python shadow150.py alongside omegaLocal.py. The code verifies the selected primes affect exactly the disjoint changed sites. It checks the moments and computes both changes at every row by integer prefixes. Common counts require both changes zero. Guaranteed counts use the interval test, which can be tighter than the general width bound.

    n        q  sign   m   k   rows   guaranteed common   W0       WL       WM       Wboth    mixed
    1000000  96   +   58 107  732050    516423   535992  −115046  −132490   −94030   −61826    49648
    1000000  96   −   58  27  732050    516423   581087  −115046  −132490  −115010  −144982   −12528
    1040000   6   +   13  14  761332    716424   719241    86693    86633    86913    88309     1456
    1040000   6   −   13   7  761332    716424   721691    86693    86633    86765    85977     −728

The last two rows use N=8000 and e=800. These examples show resolution loss, not asymptotic growth by themselves. Lean and leanchecker on Nucleus verified the finite mask bounds, row vanishing, mixed bound implication and shrinking product comparisons. The prime packing and diagonal sequence above are separate hand deductions.
