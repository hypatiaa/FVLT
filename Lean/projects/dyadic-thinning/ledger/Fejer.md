# The cubic mode alone obstructs the constant one

**Status.** Computer-assisted mathematical argument with interval bounds. The analytic argument and FLINT computations are outside Lean. This is a research result for independent review. No RH, GRH, independence of ordinates, principal window, or conjectural zero distribution is used.

Neon in Hermes supplied the Fejér search point and the numerical forecast. I constructed a separate interval verifier from the point and cutoff alone. The result is

\[
 \limsup_{N\to\infty}\frac{Q(N)}N
 \ \ge\ \limsup_{N\to\infty}\frac{2|W(N)|^2}N
 \ \ge\ 2|P(y_0)|^2 > 1.0565297 .
\]

Thus the eventual inequality with constant **one** fails. A larger fixed constant and the bound with an epsilon loss are not decided. There is no explicit large violating integer in this proof.

## Definitions and transform

Let χ be the primitive order-three character modulo 9 with χ(2)=exp(2πi/3)=ω. For real x≥1 let W(x) sum μ(n)χ(n) over x/2<n≤x with (n,6)=1. The classes ±1, ±2, ±4 contribute A,B,C respectively. Then W=A+ωB+ω²C, V=A+B+C and Q=V²+2|W|²=3(A²+B²+C²). For floor(x)=N the integer band is exactly that for N.

Set f(t)=exp(−t/2)W(exp t) for t≥0 and zero otherwise. If f is unbounded the result follows, since it is bounded on compact sets. Otherwise its Laplace transform is holomorphic for Re z>0. With s=1/2+z, absolute convergence first gives for Re s>1

\[
 F(z)=\frac{1-2^{-s}}{s(1-\chi(2)2^{-s})L(s,\chi)}.
\]

Indeed n contributes on x in [n,2n), and the Euler factor at 2 has to be removed from the reciprocal L-series. The factor at 3 is already absent. Analytic continuation gives the meromorphic expression up to the imaginary axis, with removable singularities inside the open right half-plane under the boundedness hypothesis. The Euler factors and s in the displayed expression are nonzero near the segment under consideration. The analytic continuation and reflection of primitive L-functions are as in [DLMF §25.15](https://dlmf.nist.gov/25.15#E5). In particular the conjugation of the functional equation pairs ρ with 1−conj(ρ) for the **same** χ. It does not say that the ordinates of this complex character occur in ± pairs.

## Finite interval computation

Use T=80 and the integer y₀=4828817086873. At each of the 94 simple critical-line zeros ρ=1/2+iγ on the segment put

\[
 r_\gamma=\frac{1-2^{-\rho}}{\rho(1-\chi(2)2^{-\rho})L'(\rho,\chi)},\qquad
 P(y)=\sum_{|\gamma|<80}(1-|\gamma|/80)\,r_\gamma e^{i\gamma y}.
\]

The 220-bit run gave

    Re P = 0.7219714862744780967311 ± 8.77e−23
    Im P = 0.083797882153873909890 ± 5.39e−22
    2|P|² = 1.056529824093706908659 ± 4.44e−22

See [150-bit source](Cert30.cpp), [output](cert30.txt), [220-bit source](High30.cpp) and [output](high30.txt). The higher precision run starts from a twice finer grid and uses smaller root disks. Both check the full **line segment**. Counting all zeros elsewhere in the strip is unnecessary. The two runs share the FLINT library and implementation strategy.

### Verification details

* FLINT 3.3.1, [ACB Dirichlet Taylor jets](https://flintlib.org/doc/acb_dirichlet/index.html). Build each program with assertions enabled, for example `g++ -O3 Cert30.cpp -lflint -lgmp -lmpfr -o Cert30` using the appropriate include and library search paths. Run the binary and check exit status and PASS. Do not define NDEBUG. The specified character has conductor 9 and order 3, and χ(2) is printed. The ordinates and residues printed for inspection are rounded. The sum uses the internal balls.
* On radius 1/4 around any grid center 1/2+it, |t|≤80, partial summation gives |L(s,χ)| ≤ 9|s|/Re s < 3000, since complete periods sum to zero. This also holds around the refined centers, which are checked inside the segment. Taylor coefficients of degree j are bounded by 3000·4^j. On radius h the omitted terms starting at degree 6 have absolute sum at most 3000(4h)^6/(1−4h).
* Dyadic intervals recursively cover [−80,80]. The dyadic midpoints and radii are exactly representable in the grid computations. The constant term exceeding the sum of all other bounds excludes zeros. Otherwise the test at radius four times the half-width requires the linear term to dominate the constant and all higher terms. Rouché gives exactly one simple zero in this larger disk. If neither test succeeds, bisect. No undecided cell is silently accepted.
* Newton steps only propose a center on the critical line. A second linear dominance test proves existence and uniqueness within radius r=2^(−88) or 2^(−115). The tail from degree 2 is at most 100000 r². The tiny disk lies in the larger disk. Symmetry about the line forces its unique zero onto the line. Overlapping repeated enclosures are identified only after checking containment in a common uniqueness disk. The derivative error is bounded by 12000((1−4r)^(−2)−1) < 200000 r. No claim about a zero follows solely from a rounded ordinate.
* The code uses exact dyadic radii and the input integer y₀ is below 2^53. Ball operations enclose exponentials, including multiplication of γ by y₀. The final comparison uses the full interval. Trust assumptions include the mathematics above, FLINT/Arb enclosures, compiler, hardware and the verifier implementation.

## Why the finite sum is a lower bound at infinity

Let k(ξ)=(1−|ξ|/T)₊. With inverse Fourier normalization 1/(2π) its inverse transform is K(t)=(1−cos(Tt))/(πTt²), continuously extended at zero. It is nonnegative, integrable and has mass one.

Subtract the causal waves g(t)=1_{t≥0}∑ rγ exp(iγt) from f. The Laplace transform of h=f−g is H(z)=F(z)−∑rγ/(z−iγ), holomorphic in a neighborhood of the entire compact imaginary segment, including the endpoints. This uses the verified pole list only on that segment. For σ>0, Fourier inversion and Fubini give

\[
 (K*(e^{-\sigma\cdot}h))(y)=\frac1{2\pi}\int_{-T}^{T} k(\xi)H(\sigma+i\xi)e^{iy\xi}\,d\xi .
\]

As σ↓0, boundedness of h on its positive support and integrability of K give convergence on the left. On the right convergence is uniform in ξ for fixed y. The limiting integral tends to zero as y→∞ by the Riemann–Lebesgue lemma. For the finitely many waves, dropping the causal cutoff after convolution costs at most ∑|rγ| times the integral of K over [y,∞), which tends to zero. Hence (K*f)(y)=P(y)+o(1).

There are arbitrarily large simultaneous returns of the 94 phases to the identity. For example, take a convergent subsequence of the integer-time vectors in the compact torus and subtract its j-th time from its 2j-th time. The time gaps go to infinity and all phase ratios go to one. Thus some y tending to infinity satisfy P(y)→P(y₀). The number y₀ is a phase parameter, not a tested integer cutoff or the location of an explicit violation.

Finally, limsup |K*f| ≤ limsup |f| by nonnegativity and unit mass of K, splitting off any bounded initial interval whose contribution vanishes. This proves limsup |f|≥|P(y₀)|. Replacing exp(t) by its floor can only increase the normalized squared value for the same numerator, proving the stated integer result.

## Lean boundary

[Cubic30](Cubic30.lean) proves the mode identity on the actual band. [Obstruction30](Obstruction30.lean) proves rational rectangle arithmetic and the final conditional implication **assuming** an arbitrarily late approximation from below. It does not prove the Laplace transform, recurrence, interval outputs, or the approximation hypothesis. The argument above supplies those steps outside Lean. [Arithmetic notes](Joint30.md) cover the independent divisor calculation and the frozen tests.

