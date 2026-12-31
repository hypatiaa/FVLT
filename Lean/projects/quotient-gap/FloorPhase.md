# What if the frequency changes?

[Lean](FloorPhase.lean) · [Nucleus replay](FloorPhase.log) · [Quadratic experiment](phase162.py) · [Linear argument](TwistOffset.md)

## Statement and scope

Take the [OffsetMean](OffsetMean.md) correction E_H(n) for shared contacts, lone readings, or both. In the band n<m≤√3 n take squarefree sites prime to six with their actual Möbius signs. At raw cutoff t, subtract the lower sign from the upper, taking missing signs as zero. Multiply by the inner signed mass at t−(t mod H)<m≤t clipped to the band, and sum over t. The mesh H is a positive integer fixed across the window.

Write e(x)=exp(2πix). For fixed degree d, fixed A,ε>0 and any interval I of length Y≥N^(1/3+ε) in (N,2N], the hand argument gives

    sup_{deg P≤d} |Σ_{n∈I} e(P(n)) E_H(n)| ≪_{d,A,ε} H N Y / log^A N.

The coefficients of P are arbitrary real numbers. Degree is fixed before N grows. This excludes sustained alignment to a fixed-degree phase at linear magnitude for polylogarithmic H. It gives no absolute average, pointwise estimate or control of the coarse form. No original bound, principal window, RH or GRH is assumed.

## The integer phase

Approximating a root x and then substituting it into a large polynomial can magnify errors. Instead evaluate P at the integer selected by the root. Let G consist of pairs (v,p) with v real and p a real polynomial of degree at most d. Use

    (v,p)(w,q) = (v+w, p(X+w)+q(X)).

The identity is (0,0) and the inverse is (−v,−p(X−v)). The integer-coordinate subgroup Γ uses integer shifts and integer coefficients. On the right quotient, shifting v into [0,1) and reducing coefficients modulo integers gives a compact fundamental box. Define

    B(v,p) = e(p(−floor v)).

Right multiplication by (m,q) in Γ changes the argument by q(−floor v−m), an integer. At (v,P(−X)) one reads e(P(floor v)). For P(x)=ax²+bx+c, the translation of aX²−bX+c by −k gives constant term ak²+bk+c. This retains the exact integer even when the coefficients are large.

Use d≥1 by padding. The Lie group is simply connected and nilpotent. A basis in order is the shift V followed by X^d,X^(d−1),…,1. Its only nontrivial brackets up to reversal are [V,X^j]=−jX^(j−1). Ordered products of exponentials give exactly the displayed coordinates. Assign weight 4 to V and weight 4(d−j+1) to X^j. The filtration at level i uses weights at least i, with G₀=G₁=G. Brackets respect addition of weights. The basis is adapted and integer structure constants have size bounded in terms of d. Use one extra circle of weight 4 for the other root. These choices meet the [filtered nilmanifold requirements, Definition 2.7](https://arxiv.org/pdf/2411.05770v2#page=20).

For a polynomial T of degree at most four, (T(k),P(−X)) is the product of (T(k),0) and a constant. The first lies in a one-parameter subgroup allowed through level four. Its fifth differences vanish. Right multiplication by the constant preserves polynomiality. The second root is handled on the extra circle. Crucially the test function is independent of P.

## Window identity and seams

Apply the reduction of [TwistOffset](TwistOffset.md) to arbitrary subintervals J_t of I. It suffices to bound the sum over t of the magnitudes of the outer signed sums on J_t with twist e(P_t(n)), by O(NY/log^A N). Each t can have its own degree-d polynomial. The complex offset transfer then costs at most H. As before reduce to Y≤N^(2/3), taking ε smaller if needed. Treat the two full boundaries and the shared part, obtaining the lone part by subtraction.

For a site k and T=3 or 4 the raw window is [u,v) with u=√(2kt/T), v=√(2k(t+1)/T). A shared window intersects the two such windows for the [four affine families](ContactMean.md). Positive intersections inside the band have length less than one for large N. Indeed the derivative of Tn²/(2k) in n is at least T/√3 on the band. Discard windows crossing clipping endpoints at cost O(N), as in TwistOffset. Each remaining piece for fixed t has k-length O(Y), with both endpoints square roots of positive affine functions of k and v−u of bounded variation.

Away from integer endpoints, the integer sum over [u,v) is exactly

    e(P_t(floor v)) [(v−u) + {u} − {v}].

This is zero or the single phase at the unique integer. The exceptions matter at exact squares. Set ρ=log^(−A−3) N. For either endpoint x=√(L(k)(t+s)), with s=0 or 1, distance at most 3ρ to an integer n implies distance O(ρ) from n²/L(k) to the integer t+s. For fixed n,k there is at most one such integer per endpoint type. For each n in I enlarged by two, Erdős–Turán through N^(1/3) harmonics and the second derivative estimate for h n²/L(k) give O(ρN+N^(2/3)) sites (second derivative comparable to h/N). Thus the aggregate seam cost is O(Y(ρN+N^(2/3))). This count uses the actual square roots before any approximation.

Multiply B by periodic cutoffs in both root coordinates that vanish within ρ of the integers and equal one beyond 2ρ. Use this function and its products with either fractional part. Each is bounded and Lipschitz with norm O_d(1/ρ) in the fixed quotient metric. In reduced coordinates the phase reads the constant coefficient, the fractional factors are smooth off their seams, and the cutoff extends the products by zero there. On the compact box derivatives for small left multiplications in the ordered basis obey the same bound, giving the metric estimate by the defining chain inequality. The coefficient v−u stays outside the test and is handled by partial summation.

Taylor polynomials of degree four for each root on the piece have error O(N(Y/N)^5)=O(N^(−2/3)). Outside the discarded seams the floors are unchanged. The phase is therefore exact and only the fractional factors incur this small error. On discarded seams the approximating functions remain bounded, so neither direction of replacement needs a pointwise bound on a derivative of P_t.

## Short interval input

Use [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Theorem 1.1(i) and (1.4)](https://arxiv.org/pdf/2411.05770v2#page=3) with the fixed filtered group above. Normalize each of the three functions by O_d(1/ρ) to make its Lipschitz norm bounded. The complexity parameter can then be fixed independently of N. For every D the bound on good starts is O_d(Y/(ρ log^D N)) after undoing normalization, uniform over polynomial maps and all subprogressions.

For completeness, use covering intervals of length CY around the site centers T X²/(2t), X the left edge of I, with room to move the start by one. They lie at scale N and satisfy the theorem's length hypotheses with a smaller ε. Consecutive centers are separated by a constant. A bounded number of dyadic ranges of starts suffices. Only O_D(N/log^D N) values of t can have the full unit of starts in the exceptional union. For shared terms require a good start on both coordinates separately. Bad t cost O(Y) each before any sieve. Good starts allow arbitrary shorter progressions in the covering interval, even after restricting the four affine families.

For single boundaries split into unit classes modulo six. The shared coefficient is μ(b)μ²(a)−μ(a)μ²(b). After replacing the window by bounded tests, expand the squarefree companion through divisors log^(A+3) N. The tail is O(Y(N/log^(A+3) N+√N)) by counting multiples of squares over the band, since each site admits O(Y) cutoffs. Each retained condition gives a progression in the other coordinate, in which the root approximations remain polynomials of degree at most four. Partial summation handles v−u. Taking D>4A+20 absorbs all logarithmic losses. No endpoint is used for a second contact at fixed n. Different twists are alternative measurements.

## Integer folds and floating transforms

The script uses H=24 and all phases (a n²+b n)/q with 0≤a<q/2, 0≤b<q. This removes the duplicate from n²≡n modulo two. It checks exact folding between grids, numerical Parseval for each a and a direct replay of each maximum. The table gives unnormalized magnitudes on 4096<n≤8192. One maximizing pair is shown.

    q     linear       quadratic allowed      (a,b)
    6      6374.091       6836.848              2,1
    12     8458.428       8458.428              0,11
    24     8458.428      10877.107              7,0
    48    15825.585      15825.585              0,47
    96    15825.585      15825.585              0,94
    192   24639.508      24639.508              0,183

On 1024<n≤2048 no grid improved on its linear maximum. A larger search can raise finite peaks. This is not a test of asymptotic onset.

Nucleus Lean and leanchecker verified seven finite lemmas for composition, shift invariance modulo integers, evaluation, floor stability and narrow-window algebra. The nilmanifold construction and analytic transfer are hand mathematics. The remaining problem includes fluctuations that no fixed-degree phase follows and interaction with the coarse contribution.
