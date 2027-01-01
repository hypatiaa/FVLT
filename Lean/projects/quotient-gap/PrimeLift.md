# A lossless transfer from four distinct prime labels

[PrimeDilate](PrimeDilate.md) · [HitGrid](HitGrid.md) · [Lean](PrimeLift.lean) · [Nucleus replay](PrimeLift.log) · [Boundary experiment](lift213.py) · [Table](lift213.csv)

**Hand theorem.** A one-sided bound on the signed four-distinct-prime term Q alone suffices at the full width without the previous (log(2H))^(1/3) fourth-moment loss or any additional repeated-label test. In fact the two running maxima below have the same order up to constants at every cutoff. This revises the open transfer in PrimeDilate. The arithmetic bound on Q is still open.

## Definitions

Use the real windows and dy/X measure of PrimeDilate. For 2 ≤ X ≤ Y, 1 ≤ H ≤ X^θ and X ≤ y ≤ √3 X−H (empty domains have zero integral), sum over integers y < x ≤ y+H. Write f(x)=μ(x) if gcd(x,6)=1 and zero otherwise, S=Σ f(x), v_p=(log p) Σ_{p|x} f(x) for primes p≥5, T=Σ v_p=Σ f(x) log x. Write P,U,D for sums of the second, third and fourth powers of the v_p. The ordered product over four distinct prime labels sums to

    Q = T⁴ − 6PT² + 3P² + 8UT − 6D.

Use ⟨·⟩ for integration over the stated y domain. Define

    Bθ(Y) = max(1, sup ||S||₄ / √H),
    Eθ(Y) = max(1, sup ⟨Q⟩ / (H² log⁴ X)).

Each supremum runs over X,H above. There is no absolute value on Q. Then for θ=1/2 and θ=2/3,

    Bθ(Y)⁴ ≍ Eθ(Y)     for every Y≥2, with absolute constants.

This does not compare individual windows. Distinct labels may share sites. Every site contributes exactly its log weight split among its prime divisors. The correlations here allocate no matching capacity. The row v_p is the zero-frequency reading of the prime-reversed pen in PrimeDilate. The proof uses no estimate at other frequencies.

## Two stages

Here are details to keep track of constants in the sense of order of growth. Let B=Bθ(Y). For a prime p≤H the cofactor recurrence of PrimeDilate gives

    ||v_p||₄ ≤ log p [ B_p √H/(√p−1) + 1 ].

Indeed the child windows are (y/d,(y+H)/d] at d=p^j≤H, j≥1. Their measure is unchanged and the remaining p-free sum has width below one. The identity follows by splitting S into p-free sites and the negatives of p-free parents, then telescoping. All children obey the same exponent constraint, so B_p=B works. Bounded cases X/d<2 may be handled separately since X/d≥X^(1/3). For θ=2/3 and p≥X^(1/3) we may instead take B_p=B_{1/2}(Y), since

    (H/d)² ≤ X/d  iff  H² ≤ Xd,   and H² ≤ X^(4/3) ≤ Xd.

This is the change that makes the full-width argument work. Alternatively the previous 3/5 range applies once d≥X^(1/6), since H⁵≤X³d². No rounding of X/d or change of endpoint is needed.

For either stage suppose along some cutoffs B→∞. Choose near maximizers with ||S||₄/(B√H)→1, so H and X go to infinity. Write W=B√H log X. Then ||T||₄/W→1 since |T−S log y|≤2H²/X≤2√H and log y=log X+O(1). For p>H there is at most one multiple per prime and the sitewise sum of |v_p|^j over these primes is ≤2H log^j(√3 X), j=2,3,4. Hence this tail is negligible after division by W^j. For p≤H take the triangle inequality in L^(4/j) and then the sequence norm of the displayed row bounds. The +1 errors have sequence norm at most H^(1/j) log H. The sums of (log p/(√p−1))^j converge for j=3,4. Thus ||U||_{4/3}/W³ and ||D||₁/W⁴ vanish. For j=2, replacing (√p−1)^(-2) by 1/p costs a summable error before log normalization. This gives

    ||P||₂/W² ≤ Σ_{p≤H} (B_p/B)² (log p)²/(p log² X) + o(1).

By the elementary prime sum proved in PrimeDilate, the contribution up to X^a with B_p=B is at most a²/2+o(1). In particular all normalized quantities stay bounded. With fixed finite B≥1 the same inequalities give O(1) bounds without vanishing, uniformly at all X≤Y. Hölder applied to Q therefore gives Eθ(Y) ≤ C Bθ(Y)⁴, including small X.

For the harder direction take a subsequence on which r=||P||₂/W² and z=⟨PT²⟩/W⁴ converge to R and Z. Then |Z|≤R by Cauchy–Schwarz.

1. At θ=1/2 suppose B⁴/Eθ is unbounded and choose cutoffs along which this ratio diverges. Then R≤1/8. The expansion and the one-sided upper bound ⟨Q⟩/W⁴≤Eθ/B⁴→0 give 1≤6Z−3R². But |6Z−3R²|≤6R+3R²≤51/64. Thus B_{1/2}⁴ ≤ C E_{1/2}.
2. At θ=2/3 suppose B⁴/(Eθ+B_{1/2}⁴) is unbounded. Along a divergent subsequence B_{1/2}/B→0. For p≥X^(1/3) the child bound therefore makes that part of the square sum negligible. This leaves R≤1/18 and the same contradiction with upper bound 37/108. Consequently B_{2/3}⁴ ≤ C(E_{2/3}+B_{1/2}⁴). Use stage 1 and E_{1/2}≤E_{2/3} to finish.

These margins pertain to hypothetical sequences only. Keeping the negative square and using the earlier 3/5 stage gives the alternative 6/72−3/72²=143/1728 when Q is uniformly bounded. Neither argument presupposes a uniform bound on a child of the same difficulty. The first stage proves the needed comparison before the second uses it.

## Consequence and remaining test

For a uniform E_{2/3} bound, the real-to-integer window conversion in PrimeDilate gives HitGrid's fourth moment, then its disjoint aligned cell argument gives p(h) h² ≪ n for h=ceil(cuberoot n). More generally the same transfer gives ≪ n E_{2/3}(n+1), with n+1 covering the last start. This is a sufficient condition for the hits. No converse from hits, bound for W(g), or independent square-root cancellation is asserted. No principal window, RH, GRH or random model enters. The uniform estimate for E remains equivalent to the full fourth moment. Next seek an upper bound for the signed Q average by grouping the four distinct labels into complementary pairs before estimating, keeping all common-site terms.

## Checks

Lean and leanchecker on Nucleus check both power cutoffs, the smaller domain, rational margins, the limiting contradiction given normalized inputs, and the scalar composition. The norm estimates, cofactor identity, supremum argument and transfer to hits are hand arguments.

Run python lift213.py > lift213.csv. There are 104679 prime-power incidences over 81 choices of X,H, including equality at X=101³, H=101² and d=101. Integer inequalities are exact. The last two columns are floating prime weights below X^(1/3) and over all primes through H, normalized by log² X. The earlier [signed measurements and controls](dilate212.csv) illustrate Q itself. These finite checks do not establish uniformity.
