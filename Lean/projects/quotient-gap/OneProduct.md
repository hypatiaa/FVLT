# One convolution with separated factor ranges

[Lean](OneProduct.lean) · [Nucleus replay](OneProduct.log) · [Exact test](asym181.py) · [Earlier centered sum](RoughStrip.md) · [Rotation coefficients](SignedArc.md)

**Hand reduction for review.** The cross terms and constant in the earlier method can be incorporated into one factor of a Dirichlet convolution. This separates the two factor ranges at the cost of a weaker error exponent. Neither reduction proves a fixed saving for the retained signed sum.

## Construction

Use z=1 on integers coprime to six and zero elsewhere, f=μz pointwise, u_J=f restricted to [1,J], v_J=f−u_J, s_J=Σ_{d≤J} f(d)/d. The symbol * denotes Dirichlet convolution. For large integer n put

    U=floor(n^(1/4)),   M=ceil(2√n),   L=1+log(2n),
    b=δ−u_U*z,          w(a)=v_M(a)+(s_M a/M) 1{M<a≤2M},
    g=w*b.

Here δ is the convolution identity. The correction in w uses all integers in its interval. No reciprocal of s_U or s_M is taken.

Write K(x,y)=1+1{3n²<2xy≤4n²} on n<x,y≤√3 n. Form one signed expression

    R = Σ_{gcd(x,y)≤U} K(x,y) g(x)g(y).

Then for the original W₀ and its signed reconstruction S at constant-error depth,

    |S−W₀| ≤ 2,     W₀ = R + O(n^(7/4) L^15).

A fixed saving on R would consequently transfer to W₀, up to any exponent saving strictly below 1/4 and the input saving. The reverse transfer holds at the same cost. This does not reach linear scale. The previous centered reduction had a smaller error O(n^(5/3) L^13) and retained a separate constant.

## Why the constant disappears

The identity f*z=δ gives b=v_U*z, supported above U. Expanding v_M*b gives f−u_M−u_U+u_M*u_U*z. Thus on the original band

    f = v_M*b − C,      C=u_M*u_U*z.

Take any subinterval (l,h] there and put H=h−l. Counting coprime-to-six integers in intervals costs bounded error beyond length divided by three. Thus

    Σ C(x) = s_M s_U H / 3 + O(MU),
    J_a = Σ_{l/a<e≤h/a} b(e) = −s_U H/(3a) + O(U).

The latter includes any unit contribution from δ. With t=−s_U/3 the added term has interval sum

    Σ_{M<a≤2M} s_M a J_a / M = s_M t H + O(|s_M| M U).

There are exactly M summands. Their main term cancels that of C in g−f. The two errors give O(M U L) uniformly. This is the application of the Lean lemma asymmetric with its parameter r=s_M/3.

The cancellation holds inside each row of K by adding two intervals. Since |w|≪L and |b|≤τ₂ on its support, |g|≪L τ₃. Hence the total absolute mass of g is O(nL³). Replacing the two coordinates successively costs O(n M U L⁴) by the symmetric row comparison of RoughStrip. To remove gcd>U use the weighted multiple bound there with one extra L per factor. For d≤2n,

    Σ_{d|x} |g(x)| ≪ (n/d) L³ τ₃(d).

The absolute removal cost is bounded by twice the sum of squares of these bounds for d>U, hence O(n² L^15/U) by τ₃(d)²≤τ₉(d) and the nine harmonic sums. This proves the comparison. All signed rotation coefficients were recombined before the comparison. No principal window hypothesis, RH, GRH or original power saving enters.

## What is still difficult

Every contributing x=ae has a>M and U<e<√n since x≤√3 n and M≥2√n. In a retained pair x=ae, y=cd the gcd test excludes a=c and e=d. Cross-range equality is impossible. This gives four distinct factors within each tuple. Grouping by product is exact and supplies no disjoint matching credit between different tuples.

The correction preserves a difficult arithmetic quantity. For Y≥2M,

    Σ_{M<a≤Y} w(a)/a = s_Y.

Indeed its M correction terms add s_M exactly. Applying the same mean t to the full remaining partner sum incurs a crude O(U) per first factor up to √3 n/U, giving no power saving even before logarithmic losses. The remaining task is joint control of the product sum with the two signed factors retained. The structural simplification does not justify iterating the averaging bound.

## Scope and checks

Lean verifies eight algebraic declarations including asymmetric cancellation with supplied discrepancy bounds, reciprocal restoration, and a separation inequality. The Dirichlet convolution application and growth estimates above remain hand arguments. The earlier symmetric variant in center and discrepancy uses two copies of b with a linear weight. The final separated version uses asymmetric instead.

Exact integer and rational calculations, rounded for display. The last column maximizes the absolute sum of g−f over all band subintervals by the range of prefix differences.

| n | U | M | W₀ | Before gcd exclusion | R | Max interval error |
|---:|---:|---:|---:|---:|---:|---:|
|40|2|13|39|0|0|5|
|900|5|60|254|546.68|−376.90|13.90|
|2000|6|90|252|293.47|−2138.06|12.65|
|5000|8|142|−488|−290.92|−5054.20|17.81|

The sign can change. These examples support no relative accuracy or uniform bound on R.
