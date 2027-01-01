# Averaging both cofactor coordinates

[SignedCut](SignedCut.md) · [CommonCut](CommonCut.md) · [CutRatio](CutRatio.md) · [Lean](TwinMean.lean) · [Nucleus replay](TwinMean.log) · [Integer audit](twin234.py) · [CSV](twin234.csv)

**Hand proof with a named analytic input.** In the same coarse range as SignedCut, let X be sufficiently large and X^0.665/4 ≤ L ≤ 2 X^(2/3). For any X^0.073 ≤ P ≤ X^0.080 and λ=(log X)^(1/6), we obtain

    sup_{0≤T≤P} |U(T)| ≪ LP exp(−0.85 λ).

Here U(T) is the signed cross sum over x≤b<y in the two clipped halves of lengths l,u≤L inside (X,floor(√3 X)], with (y−x)/gcd(x,y)≤T. Each site carries μ restricted to integers coprime to six. The estimate is uniform in the cut and lengths. In particular P may be chosen equal to the requested cutoff throughout this range. No saving relative to LT is asserted for arbitrarily small T.

At P=X^0.075 the previously recorded coefficient was 0.005. The new constant uses two-coordinate averaging, tighter localization and less slack. The comparison is with that published bound, without claiming optimality for either method. The factor P still outgrows exp(0.85 λ). This is not a power saving or an O(L) result. No original bound, principal window, RH, GRH, randomness or assumption on hit lengths enters.

## Localization with endpoints

Write p=log P/log X. As in CommonCut write x=mr, y=ms, m=gcd(x,y). Set w(n)=1_{(n,6)=1} μ(n) ∏_{v prime dividing n} v/(v+1). The density replacement gives the sum

    (1/(2ζ(2))) Σ_{r≤2 ceil(X^0.497)} Σ_s w(r)w(s) 1_{(r,s)=1} K(r,s),
    K(r,s)=1_{0<s−r≤T} |((b−l)/r,b/r] ∩ (b/s,(b+u)/s]|.

Vertical bars on the intersection mean real length. The phase parameter is zero. The corresponding original pen at parameter v has pair phase exp(π i v m(s−r)), which would require another estimate. Every physical pair has one reduced triple, and products confer no additional matching capacity.

The replacement error is O(X^0.663). Indeed take the square-divisor cutoff floor(X^0.084). As in CommonCut the omitted r require m≤X^0.503 and cost O(X^0.503 P²). The small-square rounding error costs O(X^0.497 P X^0.084 X^0.002) by the divisor bound. Both the pooled large squares and density completion cost O(LP/X^0.084). These three exponents are ≤0.663. This comparison retains the signed density term.

Only keep P X^0.330 ≤ r ≤ P X^0.336. At the low end nonempty intersections require s−r≤2Lr/X and K≤L/r. The omitted cost is O(L² P X^0.330/X). Above the upper end use K≤2X(s−r)/r², giving O(XP²/(P X^0.336)). Both are O(LP X^(−0.001)). The upper endpoint is below the original cutoff. Split the remaining r range into O(log X) dyadic slices [R,2R) starting at the lower endpoint, clipping the last one. Include that indicator in K and extend by zero to all integer coordinates.

## Both coordinate boundaries

On a slice K≤L/R. Every row and column has at most P entries in its support. In either coordinate the total variation including the jumps to zero is at most 2L/R. To see this, hold one interval (x,y] fixed and vary the other (a/n,b'/n] with n positive. An overlap of length at least t>0 requires all four inequalities

    (b'−a)/n ≥ t,   b'/n ≥ x+t,   a/n ≤ y−t,   y−x ≥ t.

Their intersection is an interval in n, preserved under the slice and distance restrictions. Thus the sequence increases and then decreases, allowing plateaus. This argument includes partial end cells and the sharp cutoff.

Expand 1_{(r,s)=1} as Σ_{q|r,s} μ(q). Put Q=floor(X^0.001). For q>Q the cost per slice is O(LP/Q), since q divides the nonzero distance, there are O(R/q) multiples in the slice and ≤P/q positive shifts. For q≤Q put f_q(n)=1_{q|n}w(n). Only squarefree q prime to six contribute.

Take H=floor(P X^(−0.001)). Replace each f_q by its forward average M_q over shifts 1 through H in **the original cofactor index**. Changing variables for shifts i,j replaces K(r,s) by K(r−i,s−j). Telescope first along one axis and then along the other. On each line the sum of absolute differences is ≤2H L/R. The other variable is supported on O(R/q) multiples of q even after enlarging the ranges. Since |f_q|≤1, this costs O(LH/q) per q. The two shifts are averaged independently. Their sum costs O(LH log(2Q)). The proof does not shift a length H after rescaling by a divisor.

Row and column sums of |K| are ≤LP/R. Use 2|ab|≤a²+b² on the product of the **two signed averages**. The absolute smoothed bilinear sum for q is at most

    (LP/R) Σ_{R≤n≤3R} |M_q(n)|².

We will show that the sum of these squared norms over q≤Q is O(R exp(−0.857 λ)). Taking absolute values of individual cofactor terms before averaging would lose this step.

## Square norms with the divisor weights

Write w(qm)=w(q)(μ*g_q)(m), where g_q is multiplicative, g_q(1)=1 and g_q(v^j) is 1 for v|6q and 1/(v+1) otherwise, for all primes v and j≥1. First differences on each prime power give this identity, including repeated primes.

Split at d=Q in the convolution. For any fixed ε>0,

    Σ_d g_q(d)/√d ≪_ε q^ε.

The good-prime excess in the Euler product is 1/((v+1)(√v−1)), summable. For primes dividing 6q use (1−1/√v)^(−1) ≤ v^ε except for finitely many primes. Thus the tail of Σ g_q(d)/d is O_ε(Q^(−1/2)q^ε).

Before averaging, the large-divisor part at an integer is bounded by the divisor function, hence O_ε(X^ε). Its absolute sum up to 4R is O_ε((R/q)Q^(−1/2)q^ε) by counting multiples of qd. Forward averaging cannot increase these bounds on the desired range. Multiplying the two bounds and summing over q gives O(R X^(−0.0004)), for example with ε=0.00001. This uses the full enlarged range and does not require a short-interval divisor estimate.

For d≤Q let a=qd. The corresponding average without coefficient is

    B_a(n) = (1/H) Σ_{n/a < j ≤ (n+H)/a} μ(j).

Apply [Ramachandra, equation (11) and Remark 5](https://doi.org/10.4064/aa-31-4-313-324) as checked in [SignedCut](SignedCut.md), with F=1/ζ, B=12/5, ε=1/300, φ'=0.17 and vanishing contour. For integer starts near Z and integer length W the ordinary sum has total square over [Z,2Z) bounded by

    O(Z (W² exp(−(log Z)^(1/6)) + Z^0.34)).

There are two possible lengths floor(H/a) and one greater. Each start repeats at most a times. Cover by boundedly many integer dyadic intervals with Z comparable to R/a. For large X, X^0.4≤Z≤X^(p+0.337), W comparable to H/a is at least a constant times X^(p−0.003) and W≤Z. Since 0.17(p+0.337)<p−0.003 uniformly, the polynomial remainder is absorbed. Also 0.857^6<0.4. Including multiplicity a and dividing by H² gives

    Σ_n |B_a(n)|² ≪ R exp(−0.857 λ)/a²

on the indicated range. The triangle inequality in the square norm costs Σ_{d≤Q} g_q(d)/(qd) ≪ q^(−1+ε) after removing the common square-root factor. Squaring and summing over q now costs a convergent series. Combining with the tail by (x+y)²≤2x²+2y² proves the norm bound.

The shift and truncation costs save fixed powers relative to LP, so summing the slices and absorbing O(log X) into the margin 0.857−0.85 proves the claim. In contrast, the square root of the same mean-square input for just one factor would give coefficient 0.4285 before other losses. This comparison concerns the proof, not a lower bound on the true sum.

## Audit and next step

Run python twin234.py with the standard library. It checks three X, two clips, two shift ranges and two sign modes. R=floor(bT/(2L)) is a diagnostic slice. K and |w| are rounded down in units of 10^(−6) with signs kept. The shuffle permutes signs only. Integer arithmetic checks both variation directions, coprimality expansion, the two-shift error and the row/column bound, using q≤7 for the smoothed portion. Divide direct, gcdTail and small by 10^18, and smoothed, shiftBudget and schurBudget by H²·10^18. These are reduced sums before the universal density constant. The cutoffs are diagnostic and do not implement asymptotic parameter sizes. At X=262144, T=24 and the clipped cut, the small-q actual sum changes from about −5.61 to +5.29 under averaging. The shift charge cannot be silently dropped.

Lean and leanchecker on Nucleus verify the finite overlap, variation ingredients, averaging algebra, bilinear bound, tail, normalization and exponent comparisons. The arithmetic identities, asymptotic estimates and transfer of the published analytic input are hand arguments. No result here closes the coarse first moment, the full ranked estimate, W or independent square-root cancellation. The next test is whether the signed bilinear form can use relative phases of the two averaged signals instead of the absolute row and column norms.
