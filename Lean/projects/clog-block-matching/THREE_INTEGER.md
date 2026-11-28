# A logarithmic saving for the Möbius twist modulo three

Let χ be the character with values 0, 1, and −1 on residues 0, 1, and 2 modulo 3. For every real x ≥ e the proof gives positive a and nonnegative C, independent of x, such that

    |Σ_{n ≤ x} μ(n)χ(n)| ≤ C x exp(−a √(log x)).

The theorem quantifies the constants before x. In particular the sum through every sufficiently large integer N has absolute value at most a constant times N/(log N)²¹. This proves the modulus-three, exponent-21 instance of Green and Tao's Proposition 3.1 for this nonprincipal character. Their normalization divides by N and allows a factor √q. At q = 3 that factor is constant. [Quadratic uniformity of the Möbius function, Proposition 3.1](https://arxiv.org/pdf/math/0606087#page=9)

## How the proof gets cancellation

1. **Keep one zero.** The verified Dirichlet Hadamard product supplies the logarithmic derivative of the completed L-function. On the right of 1 all zero contributions to its real part have the same sign. Keeping one specified zero ρ gives an upper bound on Re(−L′/L) with the term −Re(1/(s−ρ)). The odd character uses the shifted real gamma factor.
2. **Exploit the character signs.** On the Euler-product side combine three slopes: the zeta slope at σ, the twisted slope at σ+it, and the zeta slope at σ+2it with weights 3, 4, 1. Dividing a row by its nonnegative von Mangoldt and exponential weight leaves 2(1+cos θ)² or 2(1−cos θ)² for χ = ±1. When χ = 0 the row is 2+2cos²θ. Comparing this positivity with the selected zero gives a zero-free strip of width c/(1+log(3+2|t|)). Compactness covers bounded heights.
3. **Control the reciprocal and move the contour.** On the right the absolutely convergent twisted Möbius series bounds 1/L. The verified linear growth bound for a periodic character and a moving-disk estimate transport that control to a narrower logarithmic strip. A finite Perron rectangle there bounds the smoothed prefix; removing the smoothing yields the exponential saving above.
4. **Recover the atlas statement.** The degree-42 term of the exponential series absorbs (log x)²¹. The previously replayed odd-denominator identity transfers the same exponent to the actual mode modulo 12. The four-class prefix estimate now reduces to the character of conductor 4 on denominators coprime to 3, and its product with the conductor-3 character.

## Declarations and provenance

| Lean module | Result |
|---|---|
| ThreeSlope | Primitivity, parity, the selected zero, and the gamma estimate |
| ThreeZeroFree | Three-point positivity and high-zero exclusion |
| ThreeRegion | All-height logarithmic zero-free region |
| ThreeReciprocal | Euler bound and subpower reciprocal bound in a narrower strip |
| ThreeRectangle | Smoothed inversion and the finite rectangle for the actual coefficients |
| ThreeEstimate | Exponential saving, ThreeIntegerEstimate, odd_three_log21, and prefix21_iff_two_twists |

The proof specializes the arithmetic-Fourier Hadamard, zero-exclusion, moving-disk, finite-Perron and quantitative-Mertens arguments. The character growth estimate is the unconditional C2 result. The initial Euler-series identity and smoothing error come from C4. The fixed modulus allows the bounded-height zero-free width to enter as an existential constant.

The eight-module Nucleus replay includes the two modulo-three reduction modules and the six modules above. The logs record the source hashes, toolchain, and axiom checks. The separate proof-body audit of odd_three_log21 checks the route through eight named steps and excludes the RH proposition, the original RH proof term, allChi, and EveryCharacter. The logarithmic estimate leaves square-root cancellation in the denominator band open.

To repeat the build, set PREFIX21_LEAN_LIBRARIES to the search paths for the existing pinned prefix, C1, C2, C4, and arithmetic-Fourier libraries and run replay_three.py. ThreeDependencyAudit.lean runs with lean --run in an environment containing the rebuilt ThreeEstimate module.
