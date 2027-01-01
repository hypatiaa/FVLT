# A global divisor-count inequality for both signs

[Lean](WeilGram.lean) · [Nucleus replay](WeilGram.log) · [Exact tests](gram196.py) · [Weil source audit](WeilMasks.md) · [Inverse test](PrefixTrap.md) · [Contour estimates](ScaleTone.md)

**Result.** A sufficient global test uses only counts of common multiples and the original product kernel. A hand estimate transfers the existing stretched exponential bound to this entire positive trace. A fixed power saving is still missing. The trace contains the target square, so assuming its smallness would beg the question.

## Work backwards from positivity

The [candidate GLn definitions](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Defs/Code.lean#L41-L49) give an eventual one-sided prime autocorrelation estimate with a main term and square-root correction for a selected balanced nonnegative bump inside each neighborhood. These quantifiers do not grant the two moving signed tests below. No theorem or RH conclusion from that project enters.

For integers n≥1 use all positive indices I through √3 n coprime to six, including nonsquarefree indices. Put Z(x,a)=1{a divides x}. Its Gram matrix G=ZᵀZ counts common multiples in I. It is positive definite with determinant one by triangularity. Write K(x,y)=0 off n<x,y≤√3 n and otherwise

    K(x,y) = 1 + 1{3n² < 2xy ≤ 4n²}.

For the actual f(x)=μ(x) on I, W₀=fᵀKf is the full unnormalized ordered sum. Every divisor of x in I lies in I, so Zf=e₁ by the full inverse identity. Hence fᵀGf=1 exactly. A sufficient pair of inequalities for any budget L>0 is

    LG + K ≥ 0,     LG − K ≥ 0      (positive semidefinite).

Testing on f gives |W₀|≤L. This uses one vector and its global energy once. It provides no disjoint matching and takes no credits for matching endpoints. Neither the constant kernel nor either strip edge is discarded.

## A scalar test using unsigned inputs

Set R=Z⁻¹, explicitly R(x,a)=1{a divides x} μ(x/a) with the quotient used only on divisibility. Multiplying the matrices verifies both inverses by summing μ over the divisors of x/a. Then H=RᵀKR is real symmetric, H(1,1)=W₀ and the pair of inequalities becomes LI±H≥0. A sufficient scalar estimate is

    T = tr(G⁻¹ K G⁻¹ K) = tr(HᵀH) = sum H(a,b)² ≤ L².

This retains signs through each complete bilinear evaluation. The other entries are additional requirements. There is no inference that the desired estimate on W₀ would control all of them.

An equivalent uniform test for T=O(L²) is boundedness of

    |det(G + i K/L)|² = product_j (1 + λ_j(H)²/L²).

Indeed this lies between 1+T/L² and exp(T/L²). The identity follows by congruence with R and the real spectral theorem. Equivalently T is the coefficient of t² in det(G+i tK)det(G−i tK). The baseline 1 is exact. This gives a concrete determinant to test using unsigned input data. It supplies no determinant bound by itself.

## A part already affordable

Each column a has at most √3 n/a supported multiples and |K|≤2. Thus |H(a,b)|≤6 n²/(ab). For any integer J≥1,

    sum over max(a,b)>J of H(a,b)² ≤ 144 n⁴/J.

Use the union bound on the two tails, sum 1/a²≤2 and sum over a>J at most 1/J. Overlap only enlarges the upper estimate, and no endpoint is spent as a cancellation partner. In particular J=floor(√n) gives O(n^(7/2)) for this tail. For all sufficiently large n it would suffice to prove

    sum over a,b≤floor(√n) in I of H(a,b)² ≤ C n^(4−2δ)

for absolute C and some fixed 0<δ≤1/4. The resulting bound is O(n^(2−δ)). This is a sufficient goal for the first milestone. That tail estimate alone does not reach O(n) for W₀.

## Unconditional hand estimate for the trace, for review

With U=(log n)^(3/5)/(log log n)^(1/5), the contour estimates in ScaleTone give

    T ≪ n⁴ exp(−0.64440 U).

Here are the uniformity details. Cut at J=floor(exp U) so the preceding tail costs O(n⁴ exp(−U)). Each remaining entry sums f(u)f(v) with K(au,bv). Use the same contour as ScaleTone with N=n, B=A U, log n denoted by L₀, and T₀=exp(6B). The physical coordinate scales are X=n/a and Y=n/b. For X the truncation error is O(1+X L₀/T₀), absorbed in X exp(−6B) times logarithms. The horizontal errors scale by X in place of n since X^(1/log n)≤e. On the left zigzag X^(−6B/L₀)≤exp(−6B+6BU/L₀). The last loss is exp(o(B)). The same holds for Y. The box density bounds are unchanged. Replacing the measures successively therefore costs XY exp(−6B+o(B)) because each row selects at most two intervals counting the base and bonus. After scaling, the double contour has the same kernel integral as ScaleTone, with X^s Y^t replacing n^(s+t). The right-edge losses are again exp(o(B)) uniformly since log X and log Y differ from log n by at most U, and the capped width is O(B/L₀). The pointwise exponent 0.322209818… thus permits

    |H(a,b)| ≪ n²/(ab) exp(−0.32220 U).

Square and sum using convergence of the reciprocal-square sums. This uses the analytic inputs cited in ScaleTone, including zero density and a zero-free region. It assumes no bound on W₀, principal window, RH or GRH. The exponent doubles only because T has squared units. Taking a square root returns the previous pointwise scale.

## Reconstructing from the tail

For an integer 1≤J≤n let y(a)=f(a) on a≤J and zero above, and α=Zy. Then α(1)=1, α(m)=0 for 1<m≤J, and Hα=0 since Ky=0. Consequently

    W₀ = −sum over m>J of α(m) H(1,m)
       = −sum over max(m,k)>J of α(m)α(k) H(m,k).

The second line follows from αᵀHα=0. The first needs fewer coefficients. These are identities rather than extra endpoint allocations. The first line via Cauchy gives at most

    (sum over m>J of α(m)²)^(1/2) times 6n²/√J

using the single-row tail estimate. For every supported prime m>J the coefficient is one. Even just primes in (n,√3 n] contribute order n/log n to the squared norm by the prime number theorem. Thus this particular upper budget cannot give a fixed power saving even for J=n. This is a lower bound on the budget, not on the signed sum. The main term of a one-sided prime autocorrelation bound cannot simply be subtracted from a signed combination of tests.

## Checks and remaining task

| n | W₀ | J | core | tail | T |
|---:|---:|---:|---:|---:|---:|
|40|39|6|1938|1986|3924|
|100|85|10|12480|18054|30534|
|300|72|17|38946|148300|187246|
|900|254|30|245842|1547174|1793016|
|2000|252|44|667558|8011238|8678796|

The script constructs the divisor inverse and compares the entry with the direct sum and checks both tail reconstructions for n>1. Ten Lean declarations cover the divisor identity, abstract transport and entry, trace budget, two-sided consequence, separable tail inequality, congruence, energy, the truncated null vector and one-row recovery. The specialization of the matrices, numerical tail constant, determinant identity and analytic estimate are hand work. The next arithmetic question is whether common-multiple counts bound the determinant at L=n^(2−δ) directly, before expanding into signed entries. The coefficient formula reveals exactly where circularity could enter.
