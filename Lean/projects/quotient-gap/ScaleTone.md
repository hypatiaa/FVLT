# Signed averages and the remaining same-direction pairs

[Lean algebra](ScaleTone.lean) · [Nucleus replay](ScaleTone.log) · [Exact examples](scale192.py) · [Grouped residues](SparseTone.md) · [Earlier benchmark](LocalDetours.md)

**Unconditional hand proof for review.** Use the actual Möbius weights, with the two boundaries and the constant together. The pointwise exponential constant improves from the earlier stated 0.28926 to 0.32220 using a stronger published zero-free region. Over every fixed positive fraction of the scale the signed average and the smallest magnitude admit 0.42515. These constants multiply a sublinear function of log N. Neither conclusion gives a fixed power saving. No priority claim.

## Estimates

Let L=log N, U=L^(3/5)/(log L)^(1/5), A=((5/3)^(1/3)/48.0718)^(3/5), B=A U. Put

    m = (5/2)(4/3)^(3/5),    p = 5(2/3)^(3/5).
    A m = 0.322209818… ,      A p = 0.425158404… .

Use r=√3 and K_n(x,y)=1+1{3n²<2xy≤4n²} on n<x,y≤rn. The unnormalized W(g) sums K_n g(x)g(y) over ordered integer pairs, and W₀ uses g(x)=μ(x)1{gcd(x,6)=1}. For every b<A m,

    |W₀(N)| ≪_b N² exp(−bU).

For any fixed q≥0, take any H consecutive integers in [N,2N], with H≥c N exp(−qU) for fixed c>0. For every b below

    max_{0≤v≤1} { A m (1+v)^(2/5) − v q }

both the absolute value of the signed mean and the minimum of |W₀| on those H integers are O_{b,c,q}(N² exp(−bU)). Taking v=1 and q=0.05 gives b=0.37515. The estimate is uniform in the window start. No such improved claim is made for the mean of absolute values.

## A common contour for the entire window

Apply the construction of [SparseTone](SparseTone.md) afresh, with T=exp(6B) and d=6B/L. We justify the changing-width constants here. The coefficients of the Dirichlet series

    D(s) = 1 / [ζ(s)(1−2^(−s))(1−3^(−s))]

already include the prime signs and composite cross terms. All contours are fixed for N≤n≤2N. In what follows polynomial factors in L can depend on fixed slack parameters.

* On the disks of radius 12d centered at 1+d+i jd, for heights from 2 to 2T, log⁺|ζ|=O(log L). For large heights use [Bellotti, Theorem 1.1](https://arxiv.org/pdf/2306.10680#page=2) on the left, since d^(3/2) log(3T)=O(1), and Euler summation through the height on the right. Compact heights here avoid the pole. At the center |ζ|≥1/ζ(1+d)≫d. Jensen thus gives O(log L) zeros in radius 10d. For clarity, divide out all zeros in a disk of radius between 9d and 10d using disk Blaschke factors. Harnack applied as in SparseTone bounds the inverse of the remaining analytic factor by L^C on radius 5d. Each removed factor costs at most 20d divided by the distance to its zero. The projected logarithm averages over an interval of length d/4 or d cost O(1) per zero by dilation. Thus the selected horizontal heights in [jd,jd+d/4] and left sides between 1−2d and 1−d have |D|≤L^C. Choose heights through a last one in [T,2T], reflect and connect through bounded heights as in SparseTone.
* There are only L^C occupied rectangles by [Bellotti, Theorem 1.1 on density](https://arxiv.org/pdf/2311.05136#page=2) at 1−2d, using the same bound on d^(3/2) log(3T). The total number of segments can be much larger. Their lengths weighted by inverse height sum to O(1+log T) on the left zigzag, including connectors, since the mesh is comparable to d. The close-to-zero segment has bounded reciprocal by compactness.
* Shift the truncated Perron integrals for arbitrary prefixes in (n,rn] from 1+1/L to this zigzag. The endpoint truncation costs O(1+NL/T), the two outer horizontals O(N L^C/T), and the left side O(N L^C exp(−6B)). The signed mass on every subinterval therefore agrees within O(N L^C exp(−6B)) with the integrated density Σ Res D(s)x^(s−1), summing distinct poles inside these boxes with full multiplicity in the residue. Each occupied box contributes density O(L^C) by its closed contour. Replacing the two coordinates successively as in SparseTone, each row using two intervals, costs O(N² L^C exp(−6B)) in total. This proof uses no endpoint credits or matchings.

## The right edge of each occupied box

Write x=log(2+|jd|)/B for its scaled height. Fix any small ε>0. The right edge can be moved to real part

    1 − (B/L)(1−ε) f(x),      f(x)=min(3,x^(−2/3)).

Indeed [Bellotti, Theorem 1.3](https://arxiv.org/pdf/2306.10680#page=3) excludes zeros with deficit at most 1/[48.0718 (log |t|)^(2/3)(log log |t|)^(1/3)] at sufficiently large height. For x bounded away from zero this width times L/B is (1+o(1))x^(−2/3), uniformly up to x=6+o(1), since log B is asymptotic to (3/5)log L. Below x=3^(−3/2) use monotonicity at that cutoff and compact nonvanishing at bounded heights. This works throughout the local disk, including height perturbations O(d). The horizontal distance from the new right edge to every local zero is thus at least a fixed ε-dependent multiple of d for large N. The same disk factor estimate gives |D|≤L^C there. The old left edge is farther left. Move each closed contour separately after summing Perron. These boxes need no simplicity or mutual spacing of zeros.

For a pair of contours the integrand apart from the usual normalization is

    D(s)D(t) n^(s+t) J(s,t),

where J integrates u^(s−1)v^(t−1) over (1,r]² with weight 1+1{3/2<uv≤2}. By direct integration in [SparseTone](SparseTone.md),

    |J| ≪ 1/(|s||t|) + 1/[M (1+|Im s−Im t|)],
    M=1+max(|Im s|,|Im t|).

In particular the first denominator is essential for very different heights. Write x≥y for the scaled heights of the pair. Apart from polynomial factors the real parts give N² exp(−(1−ε)B(f(x)+f(y))). The first kernel term adds x+y to the exponent in units B, and the second adds at least x. All estimates below allow O(ε) losses in these units, since f≤3, then use arbitrarily small fixed ε.

## Which directions remain?

For x>0, x+2 f(x)≥m and x+f(x)≥p/2. These inequalities follow by minimization at (4/3)^(3/5) and (2/3)^(3/5) respectively, with the capped region immediate. Since f(y)≥f(x), the first kernel term has total cost at least p and the second at least m. This proves the pointwise claim. Opposite ordinates have difference comparable to the maximum height, so their second term costs at least 2x+2f(x)≥p as well.

More generally, for fixed κ>0, pairs with ordinate difference at least exp(κB) have cost at least min(p,m+κ) up to vanishing slack. This criterion can use the box centers since their heights differ from contour ordinates by O(d). Outside any fixed neighborhood of the minimizing height (4/3)^(3/5), the cost x+2f(x) strictly exceeds m by compactness. Thus the weakest current estimate is localized to nearly equal heights with the same direction. This is a statement about the bound, not evidence that such zeros exist.

## Signed averaging and the discrete sample

For a fixed pair put τ=Im(s+t). Averaging n^(s+t) over H consecutive integers multiplies the absolute majorant by at most a constant times

    min(1,N/(H(1+|τ|))) + O((1+|τ|)/N).

Indeed integrate over the corresponding unit cells using the primitive z^(1+s+t)/(1+s+t) and bound the cell error by the derivative. Here |τ|≤4T, so the extra error is negligible even after all polynomial factors. The same-direction case gains at least max(0,x−q/A) in units B. Equivalently for any 0≤v≤1 it gains at least v(x−q/A). Minimize (1+v)x+2f(x) to obtain m(1+v)^(2/5). The other terms already cost p=m 2^(2/5). This proves the mean estimate after absorption of polynomial factors. The common contours are essential to this integration.

When n increases by one, O(1) sites enter or leave the band. For each shared first coordinate each of the two reciprocal endpoints moves O(1) integers, so the total change in W₀ is O(N). If every value has one sign, the smallest magnitude is at most the absolute mean. Otherwise a consecutive jump crosses zero, and one magnitude is O(N). Neither argument controls every sample from the improved mean. At H/N small enough the optimization chooses v=0, losing the gain.

## Why prefix control alone cannot recover an extra denominator

Here is a control on the actual squarefree support, changing signs only. For any sequence of frequencies τ tending to infinity with τ=o(N^(1/4)), one can choose ±1 at all squarefree sites coprime to six in (N,rN], zero elsewhere, so all subinterval sums have size O(N/τ) but the full ordered form has magnitude ≫N²/τ.

First take the continuous density c cos(τ log(x/N)+φ) on the band, c=3/π². Each interval integral is O(N/τ) by the power primitive. Dividing its form by N² gives

    (c²/2) [ Re(exp(2iφ) J(s,s)) + Re J(s,conj(s)) ],  s=1+iτ.

The kernel of [DoubleTone](DoubleTone.md) satisfies

    s²J(s,s) = (r^s−1)² + (3/2)^s + 2^s − 2r^s
               + log(3/2) s (2^s−(3/2)^s).

The last difference has modulus at least 1/2. All terms outside the last product are bounded. Thus |J(s,s)|≫1/τ. Two phases differing by π/2 can realize opposite extrema of the real part, so at least one absolute value after adding the mixed term is ≥|J(s,s)| inside the brackets. This phase choice avoids an unwarranted lower bound for an arbitrary sine.

On the eligible sites give each point the corresponding cosine weight without c. Their unweighted counting discrepancy against c dx is O(√N) on every subinterval by the square-divisor expansion in [ActiveTwist](ActiveTwist.md). Partial summation gives weighted discrepancy O((1+τ)√N). Round the running sum of (1+weight)/2 down at each eligible point, take consecutive differences and convert the resulting bits to signs. Every subinterval gains discrepancy at most two since the rounding errors at its ends lie in an interval of length one. The total variations of both measures are O(N), so the two-row transfer costs O((1+τ) N^(3/2))=o(N²/τ). The same error budget preserves the prefix claim.

This rules out a general O(N²/τ²) pointwise conclusion from O(N/τ) prefixes on this support. The constructed signs need not obey prime multiplication. The test supplies no lower bound for actual Möbius signs and spends no matched endpoint twice.

## Checks and limits

The [integer example](scale192.py) sums the original signs at every integer from 5000 to 5499. The signed mean is 147.628, the absolute mean 293.448 and the largest magnitude 1397. These are illustrative only. Seven elementary Lean lemmas check an optimization inequality, exponent comparisons, frequency separation, the discrete crossing argument and the two rational threshold comparisons. The analytic argument and application to W₀ are hand work. No principal window, assumed cancellation, RH or GRH enters.

The whole sum still has only a bound of order N^(2−o(1)). A fixed power would require saving a positive multiple of L rather than U in the exponent, including in the retained near-one interactions of SparseTone. A next test is whether arithmetic information on clusters of nearby ordinates can control the same-direction contribution beyond the density and zero-free inputs. Better constants alone cannot close that gap.
