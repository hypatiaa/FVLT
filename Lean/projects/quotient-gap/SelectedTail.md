# A fixed power saving for a selected tail

**Hand proof for review.** For the actual undeleted Möbius population one can begin below n by a fixed power, choose a small multiplier coprime to six and control the entire subsequent absolute variation below linear size. The original dyadic tail is recovered up to an explicit sparse Fourier polynomial. No claim of a fixed power saving for W itself. No Lean certification or priority claim.

## Statement

Let δ = 10⁻⁶, Q the least power of two ≥ n^(1−δ), K = floor(n^1.1), and R = floor(n^(0.2δ)). Use f(a)=μ(a) on n < a ≤ √3 n coprime to six and zero otherwise. Put

    t(a) = log(a⁴/(3n⁴))/(6 log(16/9)),    G(k) = Σ f(a) exp(2π i k t(a)).
    W(s) = Σ f(a) f(d) [1+H(t(a)+t(d)+s)].
    F(q,s) = (1/q) Σ_{r=0}^{q−1} W(s+r/q),    Δ(q,s) = F(q,s)−F(2q,s).

H tests distance to the nearest integer below 1/6 with half weight at equality. The [physical form](PhysicalFold.md) W(0) retains the full mass square and the strip 3n² < 2ad ≤ 4n².

Define P by the actual readings: positive k ≤ K divisible by Q, not divisible by three, with |G(k)| > n^(1−0.9δ). Write

    C_k(s) = 2 sin(πk/3) Re(exp(2π i k s) G(k)²)/(πk).

For sufficiently large n, |P| ≤ n^(0.12δ). Uniformly for every positive integer r,

    Σ_{j≥0} sup_s |Δ(rQ·2^j,s) − Σ_{k in P, k/(rQ·2^j) an odd integer} C_k(s)|
        ≪ n^(1−0.7δ).

In particular, for all but o(R) integers r in [R,2R] coprime to six the inner sum is empty at every depth. These starting sizes rQ are of order n^(1−0.8δ). The unmodified r=1 statement retains the sparse polynomial. A factor three would wipe out the nonconstant mask trivially and is excluded from the selection.

[LateFold](LateFold.md) treats all sufficiently late dyadic folds and permits an arbitrary second input. Here both factors must be the full arithmetic population. [DeepDigits](DeepDigits.md) keeps a bounded number of exceptions at a different scale. Here the exception count may grow, even beyond the number of depths.

## Sharp approximation at polynomial height

For q≥Q replace F(q,s) by 4G(0)²/3 plus the C_k(s) for q|k, 1≤k≤K. The uniform error is O(n^0.9 log² n). To check this, use the sawtooth tail bound from [TwoTwists](TwoTwists.md) at each jump, O(min(1,1/(K u))) at distance u. Take absolute errors before averaging translations and enlarge to all integer pairs in the band.

For 1/K ≤ h ≤ 1/2 the averaged number of such pairs within h of one jump is

    ≪ h [n² + Σ_{1≤k≤K, q|k} |S(k)|²],    S(k)=Σ_{n<a≤√3 n} exp(2π i k t(a)).

Indeed the indicator is bounded by a constant times h times the Fejér kernel of order M=floor(1/(2h)), using (sin(πMu)/sin(πu))²/M and its continuous limit. Its Fourier coefficients are bounded by one. Averaging kills all nonmultiples of q. The two coordinates contribute S(k)², with modulus |S(k)|². This includes exact jumps. Sum doubled shells beginning at h=1/K, using the trivial count for the last incomplete shell. The cost is at most the bracket times O(log K/K).

The second derivative of k t(a) has magnitude comparable to k/n². The second derivative test gives |S(k)| ≪ √k+n/√k. For detail, remove intervals where the first derivative is within √k/n of an integer. There are O(1+k/n) such intervals, each of length O(n/√k). On the intervening intervals monotone phase increments stay between consecutive integers with that margin after discarding end terms. Summation by parts with the reciprocal of exp(2π i increment)−1 costs O(n/√k) per interval by the variation of cotangent. Thus the bracket is O(n²+K²/q+n² log K/q), proving the claimed error.

## Count only the sampled bad frequencies

Use Perron height Y=n^0.01. The ordinate for frequency k is shifted by −αk, α=4π/(3 log(16/9)). Call k bad if a nontrivial zero β+iγ has

    β ≥ 1−1.5δ,    |γ+αk| ≤ Y+2.

For distinct multiples of Q these windows are disjoint for large n. The height is at most 20K. By [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2311.05136#page=2) and reflection the count is

    ≪ (20K)^[57.8875 (1.5δ)^(3/2)] (log(20K))^(10393/900).

The exponent of n before logarithms is 0.11698074… δ, strictly below 0.12δ. This is a fixed-width application, unlike the bounded count at the shrinking widths in DeepDigits.

For a good k use the two half-integer sharp cutoffs of [TwoTwists](TwoTwists.md), moving Perron from 1+1/log n to 1−δ. The series is 1/[ζ(w−iαk)(1−2^(−w+iαk))(1−3^(−w+iαk))]. The absolute truncation error is O(n log n/Y), uniformly in the modulation.

We spell out the loss since δ is fixed. For each ordinate v of w−iαk use the disk centered at 1+δ+iv of radius 2.4δ. The disk is zero-free by the good condition. Take a logarithm of ζ(z)(z−1)/(z+1) on it. Its center value can be taken Oδ(1) by the Euler series. On the left [Ford, Theorem 1](https://arxiv.org/pdf/1910.08209#page=1) bounds the real part above by 4.45 (1.4δ)^(3/2) · 1.11 log n + O(log log n) for large n. On the right Euler summation suffices, and bounded heights use compactness. Borel–Carathéodory on radius 2δ has multiplier 10 for the upper real-part bound. Since

    10 · 4.45 · 1.4^(3/2) · 1.11 · √δ < 0.082,

the reciprocal zeta factor is at most n^(0.085δ) eventually. The other Euler factors stay bounded. The horizontal integrals cost O(n^(1+0.085δ)/Y), the vertical costs O(n^(1−0.915δ) log n). Hence |G(k)| ≤ n^(1−0.9δ) eventually. This proves the asserted bound on P without assuming a small original sum.

## Absolute variation and the price of changing grids

Subtract adjacent folded polynomials. Each k appears at most once for a fixed starting grid. The terms outside P cost at most

    O(n^(2−1.8δ) Σ_{k≤K, Q|k} 1/k) ≪ n^(1−0.8δ) log n.

There are O(log n) approximations through the last q≤K. For q>K the elementary centered interval discrepancy O(1/q) costs O(n²/K) over the remaining doublings. All errors fit the stated allowance. The argument also controls the supremum over shifts separately at each step.

Each k in P forbids at most the number of divisors of k/Q choices of r. This is n^o(1) uniformly since k≤K, by the elementary divisor bound. Thus at most n^(0.12δ+o(1)) choices are forbidden, whereas the interval contains asymptotically R/3 integers coprime to six. This proves the selected-grid claim.

For any allowed r, telescoping to the common limiting constant yields

    F(Q,s)−F(rQ,s) = Σ_{k in P} C_k(s) + O(n^(1−0.7δ)).

The full form remains W(s) = [W(s)−F(Q,s)] + [F(Q,s)−F(rQ,s)] + F(rQ,s). No payment for the first bracket, the exceptional sum or the constant 4G(0)²/3 is inferred. The grids are evaluations of the same ordered pairs, not extra matching capacity. The proof uses no original bound, principal window, RH or GRH.
