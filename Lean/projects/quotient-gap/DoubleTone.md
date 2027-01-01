# A leading oscillation survives the full signed strip

[Lean algebra](DoubleTone.lean) · [Nucleus replay](DoubleTone.log) · [Numerical check](tone190.py) · [Opposite frequencies](PrimeTrace.md) · [Common row](CommonRow.md) · [Twists](ActiveTwist.md)

**Conditional hand theorem for review.** Fix 1/2 < α < 1. If the Riemann zeta function has a finite nonempty set of zeros in Re s > α, let β be their largest real part and m the greatest multiplicity on that leading line. For the actual signed sum,

    0 < limsup |W₀(n)| / (n^(2β) (log n)^(2m−2)) < ∞.

In particular a uniform O(n^(2−δ)) would rule out this configuration when β>1−δ/2, or at equality if m>1. A linear bound would exclude every such finite nonempty configuration. The argument does not address infinitely many zeros approaching the supremum, nor does it infer RH from the linear bound.

## Statement in the original variables

Put L=log(3)/2, a=log(3/2), b=log 2=2L−a. On n<x≤exp(L)n set f(x)=μ(x)1{gcd(x,6)=1}. Use the unnormalized ordered sum W(g)=Σ g(x)g(y)K(x,y), with K=1+1{3n²<2xy≤4n²}. W₀=W(f). Every prime above 3 has sign −1. There is no truncation in gcd or frequency class, no cutoffs in the weights and no matching credits. The calculation includes the diagonal and all mixed contributions. It proves no disjoint matching theorem.

The [cutoff analysis](SignedPair182.md) and [common row](CommonRow.md) give a corrected comparison cost O(n^(7/4) log^15(2n)). It would mask some of the frequencies studied here. We work directly on W₀. The Dirichlet series is

    D(s) = 1 / (ζ(s)(1−2^(−s))(1−3^(−s))).

The pole of ζ at 1 gives a zero, so there is no main residue at 1.

## Uniform approximation before multiplying

Write Z for the finite exceptional set. Choose α<σ<min Re Z. For any ε>0 the reciprocal zeta function is O_ε((1+|v|)^ε) at sufficiently large |v| uniformly on σ≤Re s≤2, v=Im s. Here are details of the dependence on the hypothesis. Center a disk at 2+iv. Choose nested radii 1/2 < 2−σ < R₁ < R₂ < 2−α. For large |v| the biggest disk avoids all zeros and the pole. Take log ζ there with center value from the absolutely convergent series. Polynomial growth from Euler summation bounds its real part above by O(log |v|). Borel–Carathéodory bounds the modulus of log ζ on radius R₁ by O(log |v|). On radius 1/2 it is bounded. Hadamard three circles at radius 2−σ gives O((log |v|)^θ) with θ<1. Exponentiation proves the claim. The two local factors are bounded away from zero. On the fixed vertical line σ the remaining compact segment is regular.

Use log coordinates u=log(x/n). Let ν be the sum of atoms of mass f(x) there. Compare it to the continuous measure λ on [0,L] with density

    Σ_{ρ in Z} Res_{s=ρ} D(s) n^s exp(su).

For all integers |k|≤n⁶, using the convention exp(iku), we have

    ν̂(k) = λ̂(k) + O_ε(n^(σ+ε)).

Indeed apply truncated Perron to D(s−ik)n^(−ik) with the difference of powers of the two endpoints divided by s. Use half-integer endpoints floor(n)+1/2 and floor(exp(L)n)+1/2, line 1+1/log n and height n⁹. Absolute coefficients ≤1 give truncation O(n log(2n)/n⁹) by summing inverse distances near each endpoint and using absolute convergence elsewhere. Moving to σ crosses precisely ρ+ik. The horizontal errors are O_ε(n^(1+ε)/n⁹), the vertical error O_ε(n^(σ+ε)) by the preceding estimate with smaller epsilon and integration of 1/|s|. The endpoint quotient equals the integral of t^(s−1) between endpoints. Thus the residues give exactly the transform above after t=n exp(u), up to moving the continuous endpoints by at most one, costing O(n^(β−1)(1+log n)^(m−1)) for large n. This bound is uniform in k because the twisting factor has modulus one. Any greater multiplicities strictly to the left are absorbed by their fixed power gap.

## Recovering the sharp moving boundary

For a 2π-periodic strip indicator on (a,b], take its Fejér mean of order floor(n⁶). Its coefficient absolute sum is O(log n), by integrating the indicator against each frequency. The normalized kernel is bounded by O(min(N,1/(N t²))) for |t|≤π and N of order n⁶, by the squared sine formula. At distance d>0 from the jumps the approximation error is O(min(1,1/(Nd))).

On integer products away from equality d≫n^(−2), by the integer inequalities defining K. All these errors total O(n^(−2)). Equality at either boundary contributes O(n) in total since each x allows at most one y per boundary. For λ the density is O(H), H=n^β(log n)^(m−1), so integrating the same error over the square costs O(H² log N/N). The constant part stays unchanged. Each strip mode contributes the **square** of the transform at k since its argument is u+v. The same reasoning covers the constant. The mixed and error terms together cost

    O_ε(log n (H n^(σ+ε) + n^(2σ+2ε))) = o(H²)

for ε<β−σ. Thus W₀ equals the original sharp quadratic form on λ up to o(H²), since 2β>1. This step avoids the loss from bounding the second factor by its total variation.

## The highest surviving frequency

Divide λ by H. Its density is, uniformly on [0,L],

    Σ c_ρ exp(i Im(ρ) log n) exp(ρu) + o(1),

over zeros with real part β and multiplicity m. Each c_ρ is the leading Laurent coefficient of D at ρ divided by (m−1)!, hence nonzero. The full normalized form is a finite trigonometric polynomial in log n plus o(1), with all ordered pairs of these zeros retained. Take ρ with largest imaginary part γ among them. Only its self-pair can contribute at 2γ.

For s=ρ set R=exp(Ls), A=exp(as), B=exp(bs). Integration of exp(s(u+v)) with the full kernel gives J(s). The constant contributes (R−1)²/s². On a≤u+v≤L the strip has width u+v, and on L≤u+v≤b it has width 2L−u−v. Consequently

    s² J(s) = (R−1)² + A+B−2R + as(B−A).

Here |R|,|A|,|B|≤2. Also |B−A|≥(3/2)^β ((4/3)^β−1)>1/10. The finite zero verification of [Platt and Trudgian](https://arxiv.org/abs/2004.09765) implies |γ|>500 for a zero strictly right of 1/2. Only that finite fact is needed. Since a>0.4, |as|>200. The last term has modulus ≥20 and all others together at most 17. Thus |s²J(s)|≥3. The double-frequency coefficient c_ρ²J(ρ) survives.

The mean square of a finite exponential polynomial over [0,T] tends to the sum of squared moduli of its grouped coefficients by direct integration. This gives a positive limsup. Its derivative is bounded and the mesh of log n tends to zero, so the same holds along integer n. Boundedness gives the finite upper limsup.

## Status and next test

The zero configuration is hypothetical. The finite verification is external, and no global RH, GRH, principal window or assumed cancellation was used as an input. Lean checked only the algebraic combination, norm lower bound under supplied inequalities, mixed error inequality and uniqueness of the top frequency sum. The integration, complex analysis, limit argument and arithmetic application are hand work. The Python check compares four quadratures, with no inference about zeros.

The unconditional benchmark remains [the row bound](SignedReturn.md) O(n² exp(−c(log n)^(3/5)/(log log n)^(1/5))) using [Lee and Leong](https://arxiv.org/abs/2208.06141). There is no fixed δ gain here. The next obstacle is spectral isolation without a finite leading set. A test would need quantitative control of other pairs near the selected sum frequency and of the high-frequency tail on the same log-scale interval. A qualitative uniqueness argument for a finite maximum cannot supply that control.
