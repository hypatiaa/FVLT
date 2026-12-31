# One primitive clock for the full product strip

[Lean](CharClock.lean) · [Nucleus replay](CharClock.log) · [Worked lattice](char138.py) · [Earlier conductor split](SuccessiveClock.md) · [Auxiliary construction](ZeroPair.md)

**Result.** A single enlarged frequency conductor carries the whole original quadratic form, including the mass square. The signs are the real primitive character χ of discriminant −24 on the frequency index. There is also a sharp logarithmic version up to O(n). Neither result bounds its signed sum.

## The exact finite construction

Start with the [ranked ticks](OrientedClock.md) J(a) in (−2Q,2Q) for the sites n<a≤√3 n prime to six, with squarefree support and g(a)=μ(a) or zero. Q is a power of two. The strip is |J(a)+J(b)|<Q. Keep the same integers J, now on a clock of length N=24Q instead of 6Q. Write H_r for the cyclic indicator of distance below r from zero, half at equality. Define

    D(t)=H_(4Q)(t)−H_(4Q)(t+12Q)
    P(t)=D(t+3Q)+D(t−3Q).

On |t|≤4Q the half-period images vanish. The two intervals overlap in the narrow strip and cover the whole occupied range, so

    P(t)=1+H_Q(t)    on the occupied range.

Lean checks the local identity at integer ticks with all masks doubled, using the three relevant period translates, then its ordered sum. Equality at the actual product boundaries is excluded by coprimality. The constant one is essential. It supplies the square of the total without an auxiliary population. There is one signal and one combined kernel. The translated tests do not create new physical endpoints or prove a matching theorem.

## Why minus 24 appears (Fourier deduction by hand)

For k≠0 modulo N, the unnormalized transform of H_(4Q) is sin(πk/3) cot(πk/N) by averaging Dirichlet kernels of radii 4Q and 4Q−1. Half-period subtraction kills DC and even k. The two translations multiply by 2 cos(πk/4). On odd k the combined numerator is

    4 sin(πk/3) cos(πk/4) = √6 χ(k).

Here χ is the product of the nontrivial sign modulo 3 and the quadratic sign of 2 modulo 8. It vanishes at multiples of 2 or 3. Its positive classes are 1,5,7,11 and negative classes 13,17,19,23 modulo 24. These are the Kronecker signs (−24/k). Lean checks the residue table, multiplicativity, oddness and the witnesses 1 versus 13, 1 versus 17. Every proper divisor of 24 divides 12 or 8, so those witnesses exclude induction from a smaller modulus.

For G_k=Σ g(a) exp(−2π i k J(a)/N), inversion gives exactly

    W(g) = (√6/N) Σ_{1≤k<N} χ(k) cot(πk/N) Re(G_k²).

Every nonzero multiplier has gcd(k,N)=1, hence exact period N. Distinguish the character modulus 24 from this signal period. The previous conductor contributions have been recombined by changing the clock, not estimated separately.

## A sharp finite sum at the original log positions (hand proof)

Set h=log(4/3)/2, z(a)=log(a/(3^(1/4)n))/h and x_a=z(a)/24. Then |z|<2 and the product strip is |z(a)+z(b)|<1. On the unit circle use p(x)=P(24x) with the preceding continuum masks at Q=1. Integrating each interval gives Fourier coefficients zero at 0 and √6 χ(k)/(πk) at nonzero k, extending χ by oddness. Put

    F_k = Σ_a g(a) exp(−2π i k x_a)
        = (3^(1/4)n)^(iτk) Σ_a g(a) a^(−iτk),   τ=π/(12h).

Uniformly for real |g|≤1 on the stated sites,

    W(g) = (2√6/π) Σ_{1≤k≤n} χ(k) Re(F_k²)/k + O(n).

Here are details of the error, independent of the target.

1. The x_a lie in an arc of length less than 1/6 and have circular separation at least c/n for a fixed c>0 by the derivative of log on the band. For each fixed a, moving p by a circular distance δ affects only O(1+nδ) possible b at its finitely many jumps. The change of the full ordered sum costs O(n+n²δ), including possible boundary hits.

2. Smooth p by the probability kernel J_m proportional to |Σ_{j=0}^{m−1} exp(2π i j x)|⁴ with m=floor(n/2)+1. Its degree is at most n. The geometric sum is bounded by min(m,1/(2||x||)), where ||x|| is distance to an integer, and has magnitude at least 2m/π on ||x||≤1/(2m) by the sine formula. Its fourth power thus has integral at least a constant times m³. Integrating the upper bound times ||x|| on either side of 1/m gives O(m²). The normalized first moment is O(1/n), so step 1 charges O(n) for smoothing.

3. The same moment yields |1−Ĵ_m(k)|≤2π|k| O(1/n). Since the nonzero coefficients of p have magnitude at most √6/(π|k|), the smoothed coefficients differ from the sharp ones through n by O(1/n) each.

4. To pay for that replacement, Σ_{k=1}^n |F_k|² ≪ n Σ_a |g(a)|² ≤ n² up to an absolute factor. For a direct proof let T(x)=Σ_{k=1}^n b_k exp(2π i k x). On disjoint intervals of length c/(2n) centered at the x_a, each |T(x_a)|² is at most its interval average plus the integral of 2|T T′| there. Summing, applying Cauchy–Schwarz and using Parseval with ||T′||₂≤2πn||T||₂ gives Σ_a |T(x_a)|² ≪ n Σ|b_k|². The adjoint matrix has the same norm. Step 3 now costs O(n). The finite absolute-value and cost transfers are checked in Lean. The smoothing and sampling proofs are by hand.

## What remains

The [progression route](AnalyticPass.md) uses the same kind of a^(−it) twist. Partial summation would turn a uniform inverse-log estimate for μ(a)a^(−1−it) on the two reduced progressions and their prefixes into a bound n/log^A n on F_k, for any fixed A with the appropriate external inputs. Taking absolute values then costs O(n² log n/log^(2A) n), still above linear scale. The [two shifted tests](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Bezout.lean#L65-L80) suggest combining translations before estimation. That algebra is effective here, but no external aggregate inequality transfers automatically.

Put u(k)=Re(F_k²)/k for 1≤k≤n and zero otherwise. Each 24-block contributes the four differences u(24j+r)−u(24j+24−r) for r=1,5,7,11. Lean checks this regrouping. A uniform O(n) bound on the combined signed differences is precisely the remaining problem. No assumption of the original estimate, a principal-window bound, RH or GRH enters the reduction.

## Worked checks

    n      N        W       sharp log sum    sum of absolute terms
    40     768      39        38.4288           39.317
    900    12288    254      239.3728          541.563
    2000   24576    252      248.0469          934.680
    5000   98304   −488     −488.7071         2470.198
    10000  196608   1346    1381.1565         5911.621

The integer test checks every relevant mask tick and direct signed totals. DFT multipliers, Fourier reconstruction and sharp log readings are floating-point checks. No empirical rate is inferred.
