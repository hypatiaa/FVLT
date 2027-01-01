# Paired rotations and a low frequency square

[TwinMean](TwinMean.md) · [CommonCut](CommonCut.md) · [Lean](PhasePair.lean) · [Nucleus replay](PhasePair.log) · [Audit](pair235.py) · [CSV](pair235.csv)

**Independent hand estimate for a smooth spectral complement.** In the coarse range of TwinMean one can restrict *both* cofactor frequencies to a square of half width 1/H turns at cost O(LH), uniformly for integer H≥2. No log loss, regardless of the sharp reduced distance T. At fixed H the error is linear in L. At H growing like the square root of the maximum cutoff P it is O(L√P) instead of the trivial O(LP) for the entire sum. This is a power gain for the removed component only. The retained square still includes the constant mode. There is no new bound for the entire signed sum.

## Keep the arithmetic mask fixed

Use the notation of TwinMean, with X sufficiently large, X^0.665/4 ≤ L ≤ 2 X^(2/3), X≤b−l≤b≤b+u≤2X, 0≤l,u≤L, 0≤T≤P≤X^0.080. Write

    K(r,s) = 1_{0<s−r≤T} length( ((b−l)/r,b/r] ∩ (b/s,(b+u)/s] )
    A(r,s) = 1_{gcd(r,s)=1} w(r) w(s)
    w(r) = μ(r) 1_{gcd(r,6)=1} ∏_{p|r} p/(p+1).

Extend both arrays by zero outside positive integers. Remove the upper r cutoff R of TwinMean by summing K≤2X(s−r)/r² for r>R, at cost O(XP²/R)=O(X^0.663). Thus the actual reduced crossing U(T) equals ⟨A,K⟩/(2ζ(2)) + O(X^0.663), using the hand density replacement there. This uses no analytic mean-square input. The mask belongs to the original pair. No coprimality is asserted for shifted indices. Every physical product still has its unique gcd decomposition. No endpoints are allocated by the shifts.

## Why opposite shifts matter

Let C_j average translation by ±j along either coordinate. We claim

    ‖K−C_j K‖₁ ≪ L |j|

over the entire integer plane. This holds before testing against any bounded array. It removes the logarithmic loss of first-order shift accounting for this symmetric operation. It says nothing about a lone translation.

Take j>0. In each line fix one index m and vary the other n. Write F for the overlap without the distance cutoff. Whenever F>0 we have s>r and (s−r)X≤2Lr, by comparing two physical sites with the same positive scale. Thus each line has mass ≤2L²/X since F≤L/m and there are at most 2Lm/X distances. Also each positive distance t has total mass ≤4L since

    Σ_{r≥ceil(Xt/(2L))} F(r,r+t) ≤ 2X Σ_r (1/r−1/(r+t)) ≤ 4L.

Here and below both sums in this display have the same lower limit. This proves absolute summability after cutting at T.

Set B=ceil(jX/L). Lines m<B cost O(jL) even by the triangle inequality. On m≥B every positive overlap has n≥m/2 and m≥8j for sufficiently large X. We may restrict the second difference to n≥floor(m/2)−j. If the fixed interval is (a,b'] and the moving one (c/n,d/n], write F as

    (d/n−a)₊ − (d/n−b')₊ − (c/n−a)₊ + (c/n−b')₊.

Each hinge f is convex in n>0. Its nonnegative second differences of step j summed from N=floor(m/2)−j to infinity telescope on j progressions to Σ_{i=0}^{j−1}(f(N+i−j)−f(N+i)). Each decrement is O(Xj/m²) by the reciprocal difference and N−j≥m/5. Hence each line costs O(Xj²/m²). Summing gives O(Xj²/B)=O(jL). The estimate applies to F where all three distances lie inside the cutoff. Where all lie outside, K contributes zero. Where membership changes, each nonzero value belongs to one of O(j) distances within 2j of 0 or floor(T). The fixed-distance estimate costs O(jL) there as well, including T<j. This completes the claim on both axes. The absolute constants in this proof are unspecified.

## From the original pen to the filter

For exp(π i v n) write θ=v/2 in turns. Opposite translations multiply that wave by cos(2πjθ). Here we transform the *cofactor kernel*, not the physical lag m(s−r). A physical phase at nonzero v would still depend on the common divisor m.

Take the even nonnegative probability weights

    p_j = sinc(j/(2H))⁴ / Σ_k sinc(k/(2H))⁴,
    sinc(x) = sin(πx)/(πx),   sinc(0)=1.

The denominator is comparable to H by the terms |j|≤H and the fourth-power tail. Likewise Σ |j| p_j ≪ H. Their Fourier series vanishes outside distance 1/H from zero modulo one. Indeed the uniform density on [−1/(4H),1/(4H)] has Fourier coefficients sinc(j/(2H)) by integration. Its fourfold circular convolution has the claimed support and the fourth powers as coefficients. Absolute convergence and uniqueness give the series after normalization.

Apply this averaging operator in each axis to K to get K_H. Each is an ℓ¹ contraction and an average of C_j. Telescoping the two operations yields

    ‖K−K_H‖₁ ≪ LH,
    U(T) = ⟨A,K_H⟩/(2ζ(2)) + O(LH + X^0.663).

The frequency statement concerns K_H. No ordinary Fourier series convergence for the infinite arithmetic array A is needed. The removed component includes a smooth transition within the square. This does not bound an arbitrary sharp spectral projection. At fixed H an O(L) bound on the retained pairing is equivalent in both directions to O(L) for U in this range. For H→∞ the transfer costs LH and that equivalence is lost. No principal window estimate, RH, GRH or cancellation hypothesis enters.

## Audit and remaining arithmetic

The nine Nucleus declarations verify overlap algebra, convexity ingredients, a finite telescope, bounded testing, centered shifts, composition, the complex pen multiplier and a scalar budget example. The uniform estimates and Fourier synthesis above are hand proofs. The scalar example illustrates balancing terms and does not certify a final constant.

Run python pair235.py. The 48 integer rows test actual and shuffled signs at three scales, two clips, two cutoffs and two shifts, with a finite r cutoff R and zero padding. Prime factors in increasing order and overlaps are rounded down in magnitude at scale 10⁶. Divide base and oneWay by 10¹⁸, paired4 by 4·10¹⁸, variation1 by 10⁶ and variation4 by 4·10⁶. Every row checks both absolute error charges. At X=110592, b=191166, T=24, H=1 the actual base is about −13.38 and the four-shift average −7.76. The control changes sign. These are finite shift tests, not the infinite filter.

The bound works even for an all-positive array. Indeed the filter preserves total mass on the whole plane. The next arithmetic test is to separate low frequencies by **relative** phase along the diagonal while retaining the coprimality mask, and to quantify the near-constant response using prime multiplication. Neither the full ranked estimate nor independent square-root cancellation follows here.
