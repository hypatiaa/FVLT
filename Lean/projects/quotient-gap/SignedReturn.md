# Which population returns the signed bias?

[Finite Lean algebra](SignedReturn.lean) · [Nucleus replay](SignedReturn.log) · [Integer checks](return186.py) · [Rational integral bounds](moments186.py) · [Retained sites](Retain.md) · [Common row](CommonRow.md)

**Hand theorem using unconditional external estimates.** The large retained population is too small in signed interval sums to cancel the leading bias of the erased sites. It is the population with smaller largest prime that does so. After subtracting the common row, the erased sites exhibit a negative quadratic contribution with the true Möbius signs. Its leading term also cancels in the complete sum. No fixed power saving follows.

## Populations and inputs

Let r=√3, I=(n,rn], L=log n, U=floor(n^(1/4)), M=ceil(2√n). Use f(j)=μ(j)1{(j,6)=1}. Split f=S+R+H into its restrictions to sites pk with p prime above 2M and k≤U, sites pk with p above 2M and k>U, and all remaining sites respectively. The prime is unique. S denotes the erased population of Retain, R the retained one. Let B use the full ordered weight K=1+1{3n²<2xy≤4n²}. All sums below are unnormalized.

For each fixed A>0 write error of order A for O_A(n/L^A) in interval sums. Use the unconditional [prime number theorem error for π−li](https://arxiv.org/abs/2204.01980) and [Mertens bounds](https://arxiv.org/abs/2208.06141). The latter gives the same prefix estimate for f as for μ with a smaller exponential constant: convolve with the indicator of products of powers of two and three, splitting at √x and using the summable inverse square roots on the tail. No zero hypothesis is used.

On every subinterval of I, f and R have error of every fixed order. For R, first fix p. The k endpoints after intersection are ≥U, so the prefix bound costs O_A(n/(p L^A)) since f(pk)=−f(k). The sum of 1/p for 2M<p≤rn/U is bounded by partial summation from the prime counting upper bound. This argument leaves the small k in S untouched.

## Density of S and its slope

For n≤l<h≤rn, every k≤U has l/k>2M for large n. Thus the S sum is exactly

    −∑_{k≤U} f(k) (π(h/k)−π(l/k)).

Replacing π by li gives the integral from l to h of d(log(x/n)), with error of every fixed order, since log(l/k) is comparable to L and the harmonic loss is O(L). Here

    d(v) = −∑_{k≤U} f(k)/(k (L+v−log k)).

The Dirichlet series of f is 1/[ζ(s)(1−2^(−s))(1−3^(−s))]. Its zero at 1 has derivative 3. Partial summation with the Mertens bound justifies the limits from the right, including the differentiated series. Thus the sums of f(k)/k and f(k)log(k)/k through U are 0 and −3 respectively up to O_A(L^(−A)) for every A. The derivative has a minus sign on the logarithmic moment.

Uniformly for 0≤v≤log r,

    d(v)=3/L²+O(L^(−3)),       d′(v)=−6/L³+O(L^(−4)).

Indeed, expand (L−t)^(−j) for j=1,2 and t=log k−v through its linear term. Its remainder and the derivative of that remainder with respect to log k are each bounded by O((1+log k)²/L^(j+2)) because L−t≥3L/4. Summing against f(k)/k by partial summation keeps O(L^(−j−2)): use a prefix bound O(x/(1+log x)^6) and integrate (1+log x)^(−4) dx/x. In particular, with d₀=d(0),

    d(v) = d₀ − 6v/L³ + O(L^(−4)).

The opposite density −d represents H to every fixed interval order. The replacement J from Retain has density d to the same accuracy since its interval discrepancy against S is O(n^(3/4) log(2n)).

## Keep both coordinates before expanding

Let K₁(x,y)=1+1{3/2<xy≤2} on [1,r]² and let A₀ be its integral. Put

    D = n² ∬ K₁(x,y) d(log x) d(log y) dx dy.

The ordered B matrix on S,R,H is

    [  D   0  −D ]
    [  0   0   0 ]  +  entrywise O_A(n²/L^A) for every fixed A.
    [ −D   0   D ]

For the first replacement each row uses two intervals and the outer mass is O(n). For the second, integrate first against the density already inserted, using the same interval estimate in the other variable. Half-open endpoints are preserved for the discrete rows. Only now expand D = 9 A₀ n²/L⁴ + O(n²/L⁵). Approximating a single row prematurely to O(n/L³) would not suffice. The mixed S,H term occurs twice with opposite sign to both squares. The calculation uses a disjoint partition of the ordered sum, with no endpoint matching credits.

## Actual negative centered contribution

As in CommonRow, center each population V by V°=V−B(V,1)1/B(1,1), using every integer site for 1. The same matrix rule holds for centered populations with D replaced by

    D° = 36 C n²/L⁶ + O(n²/L⁷),
    C = Q − P²/A₀,     −0.00418 < C < −0.00417,

where P and Q integrate K₁ times log x and (log x)(log y), respectively. More precisely the common centered density integral is D minus n² times the square of the single density integral against K₁ divided by A₀. To see this, include 1 in the two row replacements with density one and O(1) interval error. B(1,1) is asymptotic to A₀ n². Centering therefore preserves the arbitrary-order error. The constant d₀ disappears exactly and the first surviving term is the square of the slope times C. Thus the S and H centered squares are negative at leading order while their mixed contribution is positive.

For the rational check put u=log x, v=log y, t=u+v, l=log r and w=min(t,2l−t). At fixed t, u ranges over an interval of length w centered at t/2. Integrate exp(t) times w, wt/2 and wt²/4−w³/12 on [0,2l] and once more on [log(3/2),log 2], splitting at l. The script uses polynomial antiderivatives, bounded logarithm series and rational enclosures of √3. Floating displays are separate from the exact interval comparison.

## Finite checks and remaining estimate

The signs are not stable at the small scales. Direct integer sums give

| n | S | R | H | B(f,f) |
|---:|---:|---:|---:|---:|
|4096|−199|134|50|−73|
|65536|−1610|2082|−486|−2047|
|1048576|−6639|17457|−10819|−26190|

A separate floor-quotient prime count reproduces −6639 and gives S=14253 at 40960000 and S=21719525 at 8100000000. These examples are not a uniform sign test.

The full unconditional benchmark from the cited Mertens bound applied to each row is O(n² exp(−c L^(3/5) (log L)^(−1/5))) for some c>0. The matrix identifies the actual bias and its centered sign but gives no better exponent. The [OneProduct comparison](CommonRow.md) costs O(n^(7/4) log^15(2n)) and [SignedArc](SignedArc.md) adds at most 2. Neither is needed to derive this matrix. The missing inequality is joint control of the residual after the shared density cancels. A useful test would retain the prime-counting remainder coupled to the complementary composite remainder before absolute values. No principal window, original power saving, RH or GRH is assumed.

Nucleus Lean and leanchecker check the reciprocal identity, finite coefficient expansion, weighted row error and regrouping. The asymptotic deductions, density transfer and integral enclosures are outside Lean.
