# Shift stability and a continuous integral for the character clock

[Lean](TwinSine.lean) · [Nucleus replay](TwinSine.log) · [Numerical check](twin139.py) · [Odd character clock](CharClock.md) · [Progression estimate](AnalyticPass.md)

**Hand result.** The full Möbius band has a common signed response across shifted grids to error O_A(n/log^A n) for every fixed A. This is a bound on differences. The common response could be larger than linear.

## Normalization

Use the original sites n<a≤√3 n coprime to six, h=log(4/3)/2, z_a=log(a/(3^(1/4)n))/h and real weights |g(a)|≤1. The product variable Z=z_a+z_b satisfies |Z|<4. Thus 1+[|Z|<1] equals the sum of centered box indicators of radii 1 and 5. Neither boundary occurs. Define

    F(t) = Σ g(a) exp(−π i t z_a /12)
    B(t) = [sin(πt/12)+sin(5πt/12)]/(πt),   B(0)=1/2
    f(t) = 2 B(t) Re(F(t)²)
    T = 2 floor(n/2)
    S(u) = Σ_{j=0}^{T−1} f(−T+2j+u),      0≤u≤2.

On odd integers k, twice the sine numerator equals √6 χ_{−24}(k) by the cosine identity and residue table. Thus S(1) is exactly the [sharp sum](CharClock.md), including both signs of the frequency. For odd n the last odd pair ±n is omitted. Its cost is O(n) by the trivial bound. Consequently S(1)=W(g)+O(n) by the earlier hand proof.

## An exact identity for the change of shift

For each ordered pair put λ_r=π(r−Z)/12 for r=1,5. Both lie in [−3π/4,3π/4]. The contribution to S(u) after summing symmetric ordered weights can be written with both λ_r and λ'_r=π(r+Z)/12. Specifically, 2 sin(πrt/12) cos(πZt/12) is the sum of the two sines. Each term sin(tλ)/t equals the integral of cos(ty) from 0 to λ, also at t=0.

Lean checks the telescoping identity

    sin y Σ_{j=0}^{T−1} cos((−T+2j+u)y) = sin(Ty) cos((u−1)y).

Hence S(u)−S(v) is the sum over a,b and the four λ values of g(a)g(b)/π times

    ∫₀^λ sin(Ty) D(y) dy,     D(y)=[cos((u−1)y)−cos((v−1)y)]/sin y.

The numerator has a double zero at zero. D extends smoothly with D(0)=0 and bounded derivatives of each fixed order uniformly in both shifts on the indicated compact arc. Two integrations by parts give

    −cos(Tλ) D(λ)/T + O(1/T²).

In particular the difference is O(n) for all bounded signals, with no separation cost near a strip boundary. Every ordered term is accounted for once through this combined test. There is no additional matched endpoint capacity.

## A smaller error on the full arithmetic signal

Now use g(a)=μ(a) without arbitrary deletions. The oscillatory factor exp(iTλ) splits as a constant times a^(±iτT) b^(±iτT), τ=π/(12h), with the same sign in both factors. Every prefix of either twisted sum on the band is O_H(n/log^H n) for any fixed H. This uses the Möbius case of [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Lemma 3.2, p. 27](https://arxiv.org/pdf/2411.05770v2#page=27) on the two reduced progressions modulo six and partial summation to remove the reciprocal weight. The frequency is O(n). Take the lemma's fixed exponent sufficiently large for the desired logarithmic saving.

For fixed b the amplitude D(λ) has bounded supremum and variation in a because λ is monotone with bounded range. One partial summation therefore retains the prefix estimate. Sum trivially over b and divide by T. The total remainder from the second integration by parts is O(1). This proves

    sup_{u,v} |S(u)−S(v)| ≪_H n/log^H n.

The arithmetic gain is on grid variation only. The original band, its endpoints and its original weights never depend on u. No principal-window estimate, original linear bound, RH or GRH is assumed.

## The integral and the missing estimate

The width-two cells tile [−T,T]. Lean proves the tiling identity and the integral transfer for a uniform pointwise hypothesis. Thus

    (1/2) ∫₀² S(u) du = ∫_{−T}^T B(t) Re(F(t)²) dt
                        = S(1) + O_H(n/log^H n)   for the full Möbius band.

The integral equals W(g)+O(n) for bounded signals by comparison with the odd grid. The smaller error need not hold for comparison to W. The [candidate crossing argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L103-L120) combines shifted measurements with an additional aggregate inequality. Here any normalized nonnegative shift average preserves the common term to sublinear error. Any bounded-total-variation signed average of total weight zero removes that term as well as the information we need. An absolute bound on the common signed integral is still required.

## Numerical check

    n       W      S(0)       S(1/2)     S(1)       integral
    40      39      38.43845   38.43466   38.42881   38.43440
    900    254     239.43996  239.39275  239.37277  239.39739
    2000   252     248.01050  248.03425  248.04691  248.03231
    5000  −488    −488.66623 −488.69423 −488.70706 −488.69163

W uses integer product cutoffs. The shifted columns are floating point and the integral uses eight-point Gauss quadrature in u. Lean checks the grid, trigonometric and conditional transfer lemmas. The analytic estimates above are hand deductions.
