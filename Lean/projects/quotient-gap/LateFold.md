# A uniform late-fold estimate including shift zero

**Hand result.** Put L = log n, λ = (L/log L)^(1/3) and Q = n exp(−cλ) for a sufficiently small absolute c > 0. For all large n, every consecutive band of centered [physical digits](PhysicalFold.md) starting at a dyadic fold size q ≥ Q has signed survivor contribution at most 192n + o(n), uniformly in the translation, including zero. The terminal centered fold itself costs at most 96n + o(n).

This advances the elementary q ≥ n cutoff by about cλ/log 2 depths for a population of positive density. It leaves order log n early depths and the constant mode. The previous occupancy cutoff may still be better for sparse populations. There is no input from the original bound, the principal window, RH or GRH.

## One full arithmetic side suffices

Take the integer sites n < x ≤ √3 n, f(x) = μ(x) 1[(x,6)=1] and arbitrary real weights |u(y)| ≤ 1 on the same band. Put z(x) = log(x⁴/(3n⁴))/log(16/9). On the circle of length six let H be one at distance below one from zero, half at equality and zero elsewhere. Define

    H_q(t) = q⁻¹ Σ_{0≤r<q} H(t+6r/q) − 1/3,
    T_q(f,u;s) = Σ_{x,y} f(x) u(y) H_q(z(x)+z(y)+s).

Then for every fixed A > 0,

    Σ_{q dyadic, q≥Q} sup_s sup_{|u|≤1} |T_q(f,u;s)| ≪_A n / L^A.

In particular the sum of absolute successive differences for this input is bounded by twice the same budget. The second input can depend on the phase. The first must have the arithmetic Fourier estimate below.

## Uniform control of the jumps

Smooth H by averaging its translates over [−δ,δ] with δ = n^(−3). For a fixed r only points within δ of the two jumps can change. The phase of product m = xy is

    t(m) = 4 log(m/n²)/log(16/9) − 2 log(3)/log(16/9).

For n² < m ≤ 3n² its span is less than eight, so a jump may have two lifts in this product range. More precisely the jumps alternate with spacings two and four, and four successive jumps span at least eight. Thus **at most three** jumps can meet the enlarged product range for all sufficiently large n. The derivative is at least 4/(3n² log(16/9)), exceeding 2δ. Each jump can therefore affect at most one integer product. Its ordered multiplicity is bounded by the divisor count τ(m). Writing D = max_{m≤3n²} τ(m), the error per translate is at most 3D.

For completeness D ≪_ε n^ε for every ε > 0. For sufficiently large primes p the factor a+1 is at most 2^a ≤ p^(aε/2), and for each of the finitely many smaller primes the ratios (a+1)/p^(aε/2) have a finite supremum. The fold averages the errors and pays the same 3D once. This handles exact boundary hits and arbitrary s.

## Combine harmonic selection and twisted cancellation

The [twisted estimate in ShiftMean](ShiftMean.md) uses [Ford's growth bound and the Vinogradov–Korobov zero-free region](https://arxiv.org/pdf/1910.08209#page=1). Keeping the exponential from that contour argument gives, for some c₀ > 0,

    |Σ_x f(x) exp(2πik z(x)/6)| ≪ n exp(−c₀λ),    1 ≤ |k| ≤ n⁵.

Indeed the twist is O(n⁵), so Perron height n⁶ still keeps all imaginary parts within 3n⁶ for large n. The factor exp(−ηL) with η proportional to L^(−2/3)(log L)^(−1/3) absorbs every fixed power of L after reducing c₀. The second Fourier sum costs at most n.

The smoothed H has absolutely summable Fourier coefficients bounded for nonzero k by O(min(1/|k|,1/(δk²))) by integrating the two interval kernels. Centering removes k = 0. Averaging the translates leaves only multiples of q. The contribution above n⁵ is O(n²/(δ n⁵)) = O(1) even before selection. The retained pairs of frequencies ±jq up to n⁵ contribute at most

    ≪ n² exp(−c₀λ) (1+log n) / q.

For Q ≤ q ≤ n² sum this geometric majorant over dyadic q, adding O((1+D) L) for both errors. Choose c = c₀/2. The result is O_A(n/L^A) for every fixed A. For larger dyadic q the elementary count |H_q| ≤ 1/q gives a total O(1). This proves the absolute estimate.

## Back to the survivors

Use [disjoint refreshes](GapRefresh.md), p the removed signs and g = f−p. The [removed-square argument](RemovedBand.md) gives |T_q(p,p;s)| ≤ 96n by averaging its uniform translated estimate, since Σp = 0. Therefore

    T_q(g,g;s) = T_q(f,f;s) − 2T_q(f,p;s) + T_q(p,p;s).

This proves the terminal bound. Subtract two late folds to control any consecutive band. The absolute sum over individual removed-square digits is outside this claim. No second matching is made. Each ordered product keeps its original coefficient, decomposed by a telescoping identity.

For the actual unshifted problem let J be the first depth with 2^J ≥ Q. With M = Σg the remaining expression to control at scale O(n) is

    4M²/3 + Σ_{0≤j<J} [T_{2^j}(g,g;0) − T_{2^(j+1)}(g,g;0)].

The late estimate holds at this designated phase even though a mean square over translations alone cannot exclude a spike. It uses the extra frequency spacing of the fold. In [finite clock language](SuccessiveClock.md) q counts translates, so increasing q descends from the largest conductor. It is not the conductor label.

## Worked lattice

At n = 900 there are at most six ordered factorizations per product in the full site list. The following centered folds use shift zero.

| q | Full square | Mixed | Removed square | Survivor square |
|---:|---:|---:|---:|---:|
| 1 | 278/3 | 2 | 4 | 278/3 |
| 16 | 359/48 | 13/8 | 3 | 347/48 |
| 32 | −259/48 | 1/16 | 33/32 | −431/96 |
| 64 | −361/192 | −19/64 | −3/64 | −4/3 |
| 256 | −79/768 | 0 | 21/256 | −1/48 |

The [script](late83_check.py) uses exact integer power comparisons on 256 translations and rational folding. The [table](late83.csv) gives the number of distinct grid offsets at each depth. Sample maxima do not bound the continuum or determine c. [Lean](LateFold.lean) and [Nucleus replay](LateFold.log) check six algebraic steps conditional on their hypotheses. The analytic estimate, product spacing, multiplicity argument and application to the arithmetic weights are hand proofs.
