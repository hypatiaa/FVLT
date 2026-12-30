# A sharp physical spectrum with one error budget

**Hand theorem.** For n ≥ 3 take any D distinct integer sites n < x ≤ √3 n coprime to six, with real weights |g(x)| ≤ 1. On the unit circle put

    t_x = (4 log(x/n) − log 3)/(6 log(16/9)),
    G_k = Σ_x g(x) exp(2πi k t_x),    M = G_0.

Let H(u) be one for distance to the nearest integer below 1/6, half at equality and zero outside. For positive integer q let T_q(s) sum g(x)g(y) over ordered pairs against

    (1/q) Σ_{0≤r<q} H(t_x+t_y+s+r/q) − 1/3.

This uses [physical translations](PhysicalFold.md) in turns. Set χ(0),…,χ(5) = 0,1,1,0,−1,−1 and extend periodically. Define

    S_q(s) = (√3/π) Σ_{1≤k≤n, q divides k} χ(k) Re(exp(2πi k s) G_k²)/k.

Then for all shifts and all q,

    |T_q(s) − S_q(s)| ≤ 3D.

The same sharp polynomial works for every fold. A difference between any two folds has error at most 6D regardless of how many intervening depths it spans. This statement gives no bound of 6D for the sum of the individual absolute errors.

## Boundary cost

The phase interval has length at most log(3)/(3 log(16/9)) < 2/3 since 3 < (16/9)². The wrap gap exceeds 1/3. The derivative of t_x exceeds 1/(2n) throughout the site interval, since 3√3 log(16/9) < 4. All active integers are odd. Hence their circular separation exceeds 1/n.

Replace each point mass by its weight times a uniform probability density on an arc of **total width** 1/(2n) centered at its phase. The arcs are disjoint. The sum of two independent displacements is symmetric, continuous in distribution and bounded in magnitude by 1/(2n). This cannot cross both jumps since 1/(2n) ≤ 1/6. At a point exactly midway any hit of a boundary has probability zero. A single entry changes in expectation by at most 1/2, including the half convention at a jump. In each row, each of the two jumps involves at most one site by separation. The total cost is at most D at every translation.

This uses the same boundary counting principle as [the global secant argument](GlobalSlope.md). Here smoothing both inputs separately also provides a spectral budget.

## Spectral cost

Write w_k = (sin v/v)² for v = πk/(2n), with w_0 = 1. By disjointness and Parseval the squared norm of the smoothed density is

    Σ_{k in Z} w_k |G_k|² = 2n Σ_x g(x)² ≤ 2nD.

The smoothed centered reading at q = 1 has an absolutely convergent expansion with nonzero terms

    h_k exp(2πi k s) w_k G_k²,    h_k = sin(πk/3)/(πk).

This follows by convolving the two box densities and integrating over the window. The coefficients are summable by the energy bound. The square retains both rotations because the product test adds the two phases. Taking an absolute square here would replace the sum by a difference.

For 1 ≤ |k| ≤ n put t = |k|/n. Concavity of sine up to π/2 gives w_k ≥ 4/π² > 1/3. The bound sin v/v ≥ 1−v²/6 on this interval gives 1−w_k ≤ π²t²/12. Therefore

    n |h_k| (1−w_k) ≤ πt/12 ≤ w_k.

For |k| > n we have n |h_k| w_k ≤ w_k. The first inequality pays for undoing the smoothing on the retained modes, the second for deleting all higher modes. Adding them against |G_k|² and dividing by n costs at most 2D in total. Conjugate frequencies combine to give S_1. Including the boundary cost proves the claim for q = 1.

Averaging over shifts r/q contracts the uniform error and keeps precisely frequencies divisible by q by the finite geometric sum. This proves the simultaneous statement. An unnormalized dilation H(qu) has a different multiplier and the argument would not give this conclusion for that operation.

## The remaining arithmetic problem

At zero shift the mask is exactly 1[3n² < 2xy ≤ 4n²] since neither equality can occur at these sites. Thus

    |W(g) − (4M²/3 + S_1(0))| ≤ 3D.

The signed sum includes the diagonal. Every positive k not divisible by three has a unique digit j = v₂(k), contributing to S_{2^j} − S_{2^(j+1)}. These digits partition the frequencies. They do not furnish extra copies of the sites. At zero shift the real part is (Re G_k)² − (Im G_k)², so each digit compares the two quadratures with the actual repeating sign pattern. The constant is paid once.

For actual refresh survivors let Q be the first dyadic size meeting the [late-fold threshold](LateFold.md). The bound on T_Q and the sharp estimate imply |S_Q(0)| ≤ 96n + o(n) + 3D. Omitting those frequencies therefore leaves the exact equivalence at linear scale

    W(g) = O(n)    iff    4M²/3 + (√3/π) Σ_{1≤k≤n, Q does not divide k}
                                    χ(k) Re(G_k²)/k = O(n).

Neither direction supplies the missing arithmetic cancellation. Without the late-fold input, taking Q > n gives the same equivalence directly with every mode. No original cancellation bound, principal window, RH or GRH is used to obtain the error estimate.

## Numerical comparison with exact products

The [script](sharp84_check.py) reconstructs the [table](sharp84.csv) from integer product comparisons at 256 translations followed by exact rational averaging. The Fourier columns use floating point. The peak error is a grid diagnostic.

| n | D | Constant | Exact centered T₁(0) | S₁(0) | Peak sampled error |
|---:|---:|---:|---:|---:|---:|
| 251 | 11 | 196/3 | 20/3 | 6.56672 | 1.28602 |
| 900 | 91 | 484/3 | 278/3 | 92.41909 | 3.98971 |
| 2045 | 164 | 400/3 | 149/3 | 51.51376 | 5.82301 |

At n = 900 the 600 positive modes remaining after removal of multiples of three have absolute envelope 432.33830. Their signed contribution is 92.41909. Adding the constant gives 253.75243 against the exact 254. The first three sharp digits at zero are all positive, so the repeating coefficient signs do not force alternation.

[Lean](SharpPhase.lean) and [Nucleus replay](SharpPhase.log) check six real algebra and finite summation steps under their displayed hypotheses. The separation, smoothing, Fourier analysis, limiting sum and arithmetic interpretation above are hand arguments.
