# Prime dilation across the actual window

This repairs the endpoint problem in the [HitTree strength audit](HitTree.md#strength-audit-by-disjoint-tiling). It studies the **full** [HitGrid](HitGrid.md) moment, a parallel formulation to [PrimeOverlap](PrimeOverlap.md). Prime labels below are the log shares of a site. They are not the unique owners in PrimeBlock. Pair and tuple expansions are correlations, with no allocation of extra matching capacity.

**Result, by hand.** At the full width, it suffices to control a signed expression consisting of four distinct prime labels plus only the 2+1+1 terms whose repeated label satisfies X^(3/5) < p ≤ H. The reduction is reversible up to absolute constants. The signed upper bound itself is open. No uniform exponent improvement for the actual Möbius sum is established.

## Precise statements

Use real X≥2, 1≤H≤X^θ, θ=2/3 unless specified. Integrate over I=[X,√3 X−H] with measure dy/X, taking an empty interval to have measure zero. Denote integration by brackets and the corresponding norms by double bars. Every site is an integer in (y,y+H]. Set f(x)=μ(x) for sites coprime to six, zero otherwise. Write S=Σ f(x).

Define v_p=(log p) Σ_{p divides x} f(x) for p≥5 prime. Thus

    T=Σ_p v_p=Σ_x f(x) log x,   P=Σ v_p²,   U=Σ v_p³,   D=Σ v_p⁴.

This is exact because the support is squarefree. A site apportions its log mass with shares log p/log x summing to one. A repeated prime in a fourth power is not a repeated physical matching credit. In the positive-turn pen the same row reads −(log p) Σ f(a) exp(π i s p a) over p-free cofactors a in the scaled interval. This report takes s=0. The argument does not bound a nonzero Fourier mode.

Use ordered products. Q has four distinct prime labels. A has multiplicities 2+1+1. For J={p:X^(3/5)<p≤H} write V,Uv,Dv for the sums of powers 2,3,4 on J. Restricting the **repeated** label to J gives A_J. Direct expansion gives

    Q=T⁴−6PT²+3P²+8UT−6D
    A=6(PT²−P²−2UT+2D)
    A_J=6(VT²−VP−2Uv T+2Dv).

In general the four labels can come from fewer than four physical sites. Define a signed test at exponent b≥0 by the one-sided inequality

    ⟨R⟩ ≤ C H² (log X)⁴ (log(2H))^b

uniformly over the stated domain. The following table lists equivalent tests for ⟨S⁴⟩ ≤ C' H² (log(2H))^b in each row. Constants can change. No absolute values are put inside the test.

| θ | b | R | Upper coefficient at a hypothetical unbounded record |
|---|---|---|---|
| 2/3 | 0 | T⁴−3P²+2D (all odd-multiplicity patterns) | 4/27 |
| 2/3 | 0 | Q+A/5 | 44/45 |
| 2/3 | 0 | Q+A_J | 667/675 |
| 3/5 | 0 | Q | 2457/2500 |
| 2/3 | 1/3 | Q | 7968/8281 |

The coefficients are limiting upper bounds under a contradiction hypothesis, not finite measurements or percentages of cancellation. In particular a log-free bound on Q alone would give the last row with a logarithmic loss. It has not been shown here to give the full log-free bound. In the last row the fourth root loses (log(2H))^(1/12).

## Boundary equivalence at full width and b=0

For a bounded sequence the continuous condition is equivalent up to constants to HitGrid's sum over all contained integer starts on (n,floor(√3 n)] at every dyadic L<ceil(cuberoot n)². This uses no interpolation assumption about the sequence.

* Continuous to discrete. First take L≤n^(2/3). For integer m the interval sum is constant over y in [m,m+1) at integer width L. All starts except possibly the last one are covered at X=n. Use X=n+1 for the entire last unit interval since √3(n+1)≥floor(√3 n)+1. For large n the last start is at least n+1. For a larger admissible L split into two equal parts, each legal for large n. Use (a+b)⁴≤8(a⁴+b⁴) and inject starts separately for each part. Bounded small n are harmless.
* Discrete to continuous. Set n=floor X. Replace each interval by floor H consecutive integers after floor y, with at most one omitted site. The right endpoint can overhang the n band by at most two sites. Keep those terms. For a fixed length floor H split it into its dyadic digits, halving any largest digit that meets or exceeds the strict threshold (one halving suffices for large n). For each position of a piece, translating floor y is injective among integer starts. A piece overhanging the band lands in the n+1 band for large n, since its start cut is at least floor(√3 n) minus O(n^(2/3)). Its length is legal there too. Apply the two discrete estimates for that piece. Each floor cell has measure at most 1/X. The L⁴ triangle inequality costs at most a constant times the sum of the square roots of the digit lengths, O(√H). The one-site error costs O(1). This also handles changing fractional parts without rounding a child into an inadmissible width.

## Cofactor recurrence and its cost

Write G_p(y,H) for S restricted to p-free sites. Fresh multiplication reverses the sign. Hence

    S(y,H) = G_p(y,H) − G_p(y/p,H/p)
    −v_p/log p = G_p(y/p,H/p)
                = Σ_{j≥1, p^j≤H} S(y/p^j,H/p^j) + G_p(y/p^(k+1),H/p^(k+1)),

where k is the largest j with p^j≤H, or zero. The final G has width below one, hence absolute value at most one. The scaled integration domain is exactly the child domain and dy/X is unchanged. For d=p^j≤H, H/d≤(X/d)^θ. X/d<2 causes only bounded cases and can be included in the moment supremum by extending it to X≥1. No floor of X/d is taken.

Put g(H)=(log(2H))^(b/4). Suppose the moment bound fails. Over all scales 1≤X'≤X take the running supremum of ||S||₄/(√H' g(H')). It is finite at finite X by the count of sites. Choose a sequence of near records at their own scales X with supremum B tending to infinity and quotient divided by B tending to one. This follows by first taking growing upper limits and choosing values within a vanishing relative error of each supremum, then lowering each upper limit to the chosen X. Necessarily H and X tend to infinity. No estimate is assumed on B. Set W=B√H g(H) log X.

On the window |T−(log y)S|≤2H²/X≤2√H and log y=log X+O(1). Thus ||T||₄/W tends to one. For 5≤p≤H the cofactor identity and the triangle inequality give

    ||v_p||₄ ≤ (log p) [B √H g(H/p)/(√p−1) + 1].

For p>H, the window contains at most one multiple of p. Summing **at the site** gives Σ_{p>H}|v_p|^j ≤ 2H log^j(√3 X) for j=2,3,4. This step avoids a large-prime triangle loss. For p≤H the +1 terms have sequence ℓ² norm at most √H log H before dividing by W, hence negligible. Minkowski in L² followed by the sequence triangle inequality shows that for any prime subset E the normalized L² norm of its square sum is bounded by

    Σ_{p∈E,p≤H} (log p)²/(p (log X)²) · (log(2H/p)/log(2H))^(b/2) + o(1).

Indeed replacing (√p−1)^(−2) by 1/p costs a summable O((log p)² p^(−3/2)) before log normalization. For powers j=3,4 use the L^(4/j) triangle inequality and convergence of Σ_p (log p)^j/(√p−1)^j. It follows that ||Σ |v_p|^j||_(4/j)/W^j tends to zero. Hölder now removes the UT, Uv T, D, Dv terms at this normalization.

Here are elementary details of the prime estimate. The product of primes in (m,2m] divides the central binomial coefficient, so the sum of log p up to t is O(t) by dyadic summation. In log(floor(t)!) the contribution of powers p^k with k≥2 is O(t) by convergence of Σ_p log p/(p(p−1)). Replacing floor(t/p) by t/p costs O(t). Integral comparison for log factorial gives Σ_{p≤t} log p/p=log t+O(1). Partial summation yields Σ_{p≤t}(log p)²/p=(log t)²/2+O(log(2t)). Removing 2 and 3 changes bounded terms only.

For b=0 the total normalized square norm has limsup at most θ²/2. At θ=2/3 the part excluding J has limsup at most 9/50 and J at most 2/9−9/50 by the same estimate on that interval. For b=1/3 use partial summation with the decreasing weight in the displayed bound. The O(log(2H)) cumulative error times bounded total variation is negligible after normalization. Put u=log p/log(2H) and extend the nonnegative integral to [0,1]. Its limiting upper bound is

    (2/3)² ∫₀¹ u(1−u)^(1/6) du = (4/9)(6/7−6/13)=16/91.

## Closing the conditional implication

Under any signed test in the table its normalized upper integral divided by W⁴ has limsup at most zero because B diverges. Pass to a convergent subsequence of bounded normalized norms. Write r for the limit of ||P||₂/W² and z for the limit of ⟨PT²⟩/W⁴. Cauchy gives z≤r. The first row would require 1≤3r²≤4/27. For R=Q+(1−a)A the identity is

    T⁴−R = 6a PT²+(3−6a)P²+(4−12a)UT+(12a−6)D.

At a=4/5 the limiting right side divided by W⁴ is at most 44/45. In fact every fixed 1/2≤a<23/28 contracts at r≤2/9. At a=1 the bound 6r−3r² is at most 2457/2500 for r≤9/50 and 7968/8281 for r≤16/91. Substituting 2/9 gives 32/27, which only diagnoses a failure of this bound to contract.

For the narrower slice put P0=P−V. Direct expansion gives

    T⁴−Q−A_J = 6P0 T²−3P0²+3V²+(12Uv−8U)T+6D−12Dv.

Use r0=lim ||P0||₂/W² and v=lim ||V||₂/W². The normalized upper bound is 6r0−3r0²+3v² ≤ 2457/2500+3(19/450)²=667/675. In every row this contradicts the normalized fourth moment tending to one.

Conversely if the corresponding fourth moment holds, use a fixed finite B≥1 bounding all child quotients. The same estimates now give O(1) normalized norms, including the tail and error terms, without requiring any vanishing. Hölder and the identities bound even the absolute integrals of the stated signed expressions at the required order. This proves the equivalences. There is no bootstrap from an assumed finite universal moment in the forward argument.

For large X a site in the band cannot contain two factors above X^(3/5) since X^(6/5)>√3 X. In J the cofactor interval has width H/p<X^(1/15), and the p-free mask is automatic since each cofactor is smaller than p. The repeated label is therefore tied to a single disjoint family of physical sites per prime. This does not grant independent budgets to its appearances in a correlation.

## Verification and limits

[Lean](PrimeDilate.lean) · [Nucleus replay](PrimeDilate.log) · [Script](dilate212.py) · [Data](dilate212.csv).

Lean checks the interval and width algebra, telescoping given the row recurrence, polynomial identities, rational margins, contradiction from the normalized limiting inputs and the slice size comparisons. The analytic norm estimates, prime summation, continuous/discrete conversion, arithmetic identification and selection of the records are hand proofs. No RH, GRH, principal window or statistical hypothesis is used.

Run python dilate212.py > dilate212.csv. Integer and half-integer widths use unit and half-unit start cells with a clipped final cell. Integer cofactor coefficients and their telescoping tails are checked at the first start of each actual row. M is the integral divided by H² under dy/X. The log quantities T4,Q,A,R=Q+A/5,A_slice,R_slice=Q+A_slice have the extra divisor log⁴ X. They are floating diagnostics with periodic recomputation. The final column is an aggregation consistency check. Permuted and clustered signs preserve support and use site log shares, but break the true cofactor law. The mismatch column compares first-start prime coefficients with the actual law. These controls do not establish a uniform gain.

At X=512000 and H=6399.5 the actual normalized Q and A_slice were approximately 0.03872 and 0.00209. The clustered Q exceeded 10788. The next test is the signed interaction within Q and the short repeated-label correction, retaining the cofactor masks and both interval endpoints. Neither the open signed test nor independent cancellation has been proved.
