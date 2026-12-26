# The cubic mode alone obstructs the constant one

**Status.** Computer-assisted mathematical argument with interval bounds. The analytic argument and FLINT computations are outside Lean. This is a research result for independent review. No RH, GRH, independence of ordinates, principal window, or conjectural zero distribution is used.

Neon in Hermes supplied the search point and ran a [Sage certificate](Neon/cert_T80.json) via Hurwitz zeta and Krawczyk boxes. I built a separate verifier using Taylor jets directly for the Dirichlet L-function and Rouché disks. Both use Arb. This is verification of a known witness, with no new blind forecast. The result is

$$
 \limsup_{N\to\infty}\frac{Q(N)}N
 \ \ge\ \limsup_{N\to\infty}\frac{2|W(N)|^2}N
 \ \ge\ 2|P_K(y_0)|^2 > 1.27037586 \qquad(T=120).
$$

Thus the eventual inequality with constant **one** fails. A larger fixed constant and the bound with an epsilon loss are not decided. There is no explicit large violating integer in this proof.

## Extension at the same logarithmic point

Neon reported a JEPA extension in Hermes. The predicted counts 125 and 157 each missed by one. The checks here use [the revealed data](Neon/cert_T100_T120.json), not blind predictions. The last two columns give 2|P|² rounded for display.

| T | Simple zeros | Fejér | Odlyzko–te Riele |
|---|---:|---:|---:|
| [80](Audit31.txt) |94|1.0565298241|1.1242617918|
| [100](Audit100.txt) |126|1.1197335031|1.2163505797|
| [120](Audit120.txt) |158|1.1644940815|1.2703758656|

For T=120 use the proof below with the following explicit changes. [Direct jets](Audit120.cpp) use 4500 in place of 3000 (9·121/(1/4)<4500), and 320000r for derivative perturbation. The same tiny disk tail 100000r² works. [The inner contour](Inner120.cpp) at ±120.0625 uses 2400000 since 81·121·122/(5/8)<2400000. [Winding 158](Inner120.txt) exhausts the inner box. With ∑|rγ|<1580 the same bounds on H and H′ hold, the integration-by-parts error is less than 7·10¹³/y, and the causal tail uses 1580 in place of 940. The T=100 line check is [here](Audit100.cpp).

[Witness120](Witness120.lean) and [replay](Witness120.log) cover all 158 entries given external enclosures. [Bridge120](Bridge120.lean) and [replay](Bridge120.log) combine this with recurrence, explicitly assuming the value at the torus identity and the analytic transfer of an eventual bound. Take P on torus coordinates zγ to be twice the squared modulus of the kernel sum at y₀ with each term multiplied by zγ. An eventual bound q(N)=Q(N)/N≤b implies |f(t)|≤√(b/2) eventually, hence 2|P_K(y₀+n)|²≤b+o(1) by the convolution argument below. This is the transfer hypothesis. Compile Late31 and Witness120 before Bridge120. These files are separate from Neon's Mod9Energy development.

## Definitions and transform

Let χ be the primitive order-three character modulo 9 with χ(2)=exp(2πi/3)=ω. For real x≥1 let W(x) sum μ(n)χ(n) over x/2<n≤x with (n,6)=1. The classes ±1, ±2, ±4 contribute A,B,C respectively. Then W=A+ωB+ω²C, V=A+B+C and Q=V²+2|W|²=3(A²+B²+C²). For floor(x)=N the integer band is exactly that for N.

Set f(t)=exp(−t/2)W(exp t) for t≥0 and zero otherwise. If f is unbounded the result follows, since it is bounded on compact sets. Otherwise its Laplace transform is holomorphic for Re z>0. With s=1/2+z, absolute convergence first gives for Re s>1

$$
 F(z)=\frac{1-2^{-s}}{s(1-\chi(2)2^{-s})L(s,\chi)}.
$$

Indeed n contributes on x in [n,2n), and the Euler factor at 2 has to be removed from the reciprocal L-series. The factor at 3 is already absent. Analytic continuation gives the meromorphic expression up to the imaginary axis, with removable singularities inside the open right half-plane under the boundedness hypothesis. The Euler factors and s in the displayed expression are nonzero near the segment under consideration. The analytic continuation and reflection of primitive L-functions are as in [DLMF §25.15](https://dlmf.nist.gov/25.15#E5). In particular the conjugation of the functional equation pairs ρ with 1−conj(ρ) for the **same** χ. It does not say that the ordinates of this complex character occur in ± pairs.

## Finite interval computation

Use T=80 and the integer y₀=4828817086873. At each of the 94 simple critical-line zeros ρ=1/2+iγ on the segment put

$$
 r_\gamma=\frac{1-2^{-\rho}}{\rho(1-\chi(2)2^{-\rho})L'(\rho,\chi)},\qquad
 P_F(y)=\sum_{|\gamma|<80}(1-|\gamma|/80)\,r_\gamma e^{i\gamma y}.
$$


Write P_K for the same sum with multiplier m_K(u)=(1−|u|)cos(πu)+sin(π|u|)/π for |u|≤1, zero outside, u=γ/80. The [190-bit verifier](Audit31.cpp) gave [these enclosures](Audit31.txt).

    Fejér                1.056529824093706909 ± 8.49e−19
    Odlyzko–te Riele     1.124261791768723380 ± 8.06e−19

Neon's [Sage implementation](Neon/certify_T80.py) gives compatible intervals for both. Use its interval strings, since the additional decimal summaries are machine floats. The published Sage copies write JSON in the current directory. Run in a fresh directory.

### Verification details

* FLINT 3.3.1, [ACB Dirichlet Taylor jets](https://flintlib.org/doc/acb_dirichlet/index.html). Build each program with assertions enabled, for example `g++ -O3 Audit31.cpp -lflint -lgmp -lmpfr -o Audit31` using the appropriate include and library search paths. Run the binary and check exit status and PASS. Do not define NDEBUG. The specified character has conductor 9 and order 3, and χ(2) is printed. The ordinates and residues printed for inspection are rounded. The sum uses the internal balls.
* On radius 1/4 around any grid center 1/2+it, |t|≤80, partial summation gives |L(s,χ)| ≤ 9|s|/Re s < 3000, since complete periods sum to zero. This also holds around the refined centers, which are checked inside the segment. Taylor coefficients of degree j are bounded by 3000·4^j. On radius h the omitted terms starting at degree 6 have absolute sum at most 3000(4h)^6/(1−4h).
* Dyadic intervals recursively cover [−80,80]. The dyadic midpoints and radii are exactly representable in the grid computations. The constant term exceeding the sum of all other bounds excludes zeros. Otherwise the test at radius four times the half-width requires the linear term to dominate the constant and all higher terms. Rouché gives exactly one simple zero in this larger disk. If neither test succeeds, bisect. No undecided cell is silently accepted.
* Newton steps only propose a center on the critical line. A second linear dominance test proves existence and uniqueness within radius r=2^(−104). The tail from degree 2 is at most 100000 r². The tiny disk lies in the larger disk. Symmetry about the line forces its unique zero onto the line. Overlapping repeated enclosures are identified only after checking containment in a common uniqueness disk. The derivative error is bounded by 12000((1−4r)^(−2)−1) < 200000 r. No claim about a zero follows solely from a rounded ordinate.
* The code uses exact dyadic radii and the input integer y₀ is below 2^53. Ball operations enclose exponentials, including multiplication of γ by y₀. The final comparison uses the full interval. Trust assumptions include the mathematics above, FLINT/Arb enclosures, compiler, hardware and the verifier implementation.


### Completeness and boundary control

[Outer](Box31.cpp) and [inner](Inner31.cpp) counterclockwise contours enclose respectively [95 zeros](Box31.txt) on the rectangle [−1/8,9/8] × [−80,80] and [94](Inner31.txt) on [1/4,3/4] × [−80−1/16,80+1/16], counted with multiplicity. Here and below the rectangles are in the s-plane. Both contain the same 94 disjoint simple critical-line roots. Only the outer contains the trivial zero at 0.

Indeed A(u)=∑_{n≤u}χ(n) is periodic with mean zero since χ is even and sums to zero over a period (pair n with 9−n). Thus B(u)=∫₁ᵘ A(v)dv is bounded by 81. Twice integrating by parts gives L(s)=s(s+1)∫₁^∞ B(v)v^(−s−2)dv down to Re s>−1 by continuation. This gives the zero at 0 and a bound 81·81·82/(5/8)<1200000 on radius 1/4 about any contour center. Both contours use degree 7 jets with remainder at most 1200000(4h)^8/(1−4h) on half-segments of length h. Each accepted segment lies under L in a disk about its midpoint value avoiding zero by more than 10⁻⁹. Therefore the change of argument is the principal argument of the endpoint ratio. The total divided by 2π encloses only the recorded integer.

### From a finite witness to arbitrarily late violations

For either multiplier m, write K for the inverse transform of m(ξ/T) with normalization 1/(2π). The two time kernels are

$$
 K_F(t)=\frac{1-\cos(Tt)}{\pi Tt^2},\qquad
 K_K(t)=\frac{4\pi T\cos^2(Tt/2)}{(\pi^2-(Tt)^2)^2}
$$
with removable singularities filled by continuity. These follow by autocorrelation of the unit interval indicator and of √2 cos(πu) on [−1/2,1/2], respectively. Both are nonnegative with integral m(0)=1. Both multipliers have total variation 2 since the second has derivative −π(1−u)sin(πu) on (0,1).

Subtract the causal waves g(t)=1_{t≥0}∑ rγ exp(iγt) from f. Their removal leaves the transform H(z)=F(z)−∑ rγ/(z−iγ), holomorphic throughout the translated inner rectangle. On its boundary |s|≥1/4, |1−χ(2)2^−s|>1/10, |1−2^−s|≤2, |L|≥10⁻⁹, and each pole is at least 1/16 away. The verifier checks each |rγ|<10. Thus |H|≤8·10¹⁰+16·940<10¹¹ throughout by the maximum principle. Cauchy's estimate gives |H′|≤1.6·10¹² along i[−80,80].

Apply Fourier inversion to the kernel and Fubini to (f−g)(t)exp(−σt), σ>0. Let σ decrease to zero by dominated convergence in time and continuity on the compact frequency interval. For y>0, integration by parts gives

$$
 |K*(f-g)(y)|=\left|\frac1{2\pi}\int_{-80}^{80}m(\xi/T)H(i\xi)e^{i\xi y}\,d\xi\right|
 \le\frac{2\cdot10^{11}+160\cdot1.6\cdot10^{12}}{2\pi y}<\frac{5\cdot10^{13}}y .
$$

Extending g to the full waves gives P(y) exactly after convolution. The extension costs at most 940 times the kernel integral from y to infinity, bounded respectively by 940·2/(πTy) and 940·16π/(3T³y³) for Ty≥2π. Hence K*f(y)=P(y)+o(1). No unseen high-frequency zero sum was discarded.

The explicit error alone is too big at y₀. In the compact torus take the vector of exp(iγ) and choose an increasing sequence n_j whose powers converge. The powers at d_j=n_{2j}−n_j tend to the identity with d_j≥j. Consequently P(y₀+d_j)→P(y₀), without assuming linear independence. Since f is bounded in this case, the convolution with a probability kernel has limsup of its modulus at most limsup |f| by splitting off a fixed initial interval whose translated kernel mass tends to zero. Squaring and using Q≥2|W|² and floor(x)≤x gives the claimed integer limsup. The point y₀ is a logarithmic phase reference, not an integer cutoff.

### Lean scope on Nucleus

[Late31](Late31.lean) proves compact recurrence, a general late-exceedance transfer under eventual domination with vanishing error, and continuous probability-integral Jensen for squared complex norms. [Replay](Late31.log). [Witness31](Witness31.lean) checks four integer lists of length 94, their exact sums and the two lower bounds given entrywise enclosures. [Replay](Witness31.log). [The generator](table31.py) takes the first four columns of Audit31.txt, floors of 10¹² times the real and imaginary components in F, K order. Both coordinate totals are positive for each kernel. Run the generator with Python 3 in the same folder, then use Lean 4.35.0 with Mathlib and leanchecker. Only the standard three axioms occur. Lean does not verify the ball library, the enclosure hypotheses, the contour argument or the Fourier transfer for this L-function. The overall result remains a computer-assisted argument for review.


Neon's [Mod9Energy](Neon/Mod9Energy.lean) includes the 94-term certificates, exponential-sum recurrence and the conditional integral transfer eventual_exceedance_of_ingham. A separate [Nucleus kernel replay](Neon/Mod9Energy.log) succeeded. In this formulation take x,y to be the real and imaginary parts of √2 f. The later Priority A modules derive the integral approximation under the locked hypotheses and prove the kernel tail bounds. The concrete arithmetic inputs still need verification.

[Cubic witness · Kernel repair and analytic bridge](PriorityA/README.md)
