# Keeping the near-one zeros together in the full signed strip

[Finite Lean algebra](SparseTone.lean) · [Nucleus replay](SparseTone.log) · [Synthetic checks](sparse191.py) · [Double frequency](DoubleTone.md) · [Earlier detours](LocalDetours.md)

**Unconditional hand reduction for review.** For every sufficiently small fixed d>0 and every sufficiently large integer n there is a finite family of disjoint contour boxes containing in total O_d(n^c) zeta zeros with multiplicity, c=C d² for an absolute C and c≤d/16. They lie to the right of 1−2d at heights at most 2 n^d. Keeping their grouped residues gives the full ordered sum with error O_d(n^(2−d/2)). No spacing, simplicity, finite exceptional set, or largest real part attained is required. The fixed saving applies to the error. The retained quadratic sum has no proved fixed saving.

## The exact target

Set r=√3, I=(n,rn], and K(x,y)=1+1{3n²<2xy≤4n²}. For finite complex measures let B integrate K against the two measures without conjugation. On integer weights W(g)=B(g,g), with the obvious atomic interpretation. Write ν for the measure on I with coefficients μ(x)1{gcd(x,6)=1}, so W₀=W(ν). The diagonal and all composite and prime contributions are included. There is no matching, endpoint credit, principal window, assumed cancellation bound, RH or GRH.

Write D(s)=1/[ζ(s)(1−2^(−s))(1−3^(−s))]. To each occupied box Q attach the continuous measure

    dλ_Q(x) = [Σ_{ρ in Q} Res_{s=ρ} D(s) x^(s−1)] dx,  x in I.

Sum distinct poles, retaining the full residue at each multiple pole. Put λ=Σ_Q λ_Q. The reduction is

    W₀(n) = Σ_{Q,R} B(λ_Q,λ_R) + O_d(n^(2−d/2)).

In particular this is a signed sum of double residues of D(s)D(t)n^(s+t)J(s,t), where

    J(s,t) = ∫_{1<u,v≤r} (1+1{3/2<uv≤2}) u^(s−1) v^(t−1) du dv.

This keeps the constant, both orders, cross terms and true product boundaries. For simple isolated poles the coefficients involve reciprocal derivatives, but estimating these separately is unnecessary. The box sum is independent of the order in which residues inside each box are listed.

## Building the boxes with a polynomial reciprocal bound

Here and below constants in O(d log T) multiplying d log T are absolute. Additive O_d(1) is harmless. Put T=n^d. The following local argument explains why shrinking d buys more than the cost of the contour.

For integer j with 2≤jd≤2T consider the disk centered at 1+d+i jd of radius 12d. Take d small enough that its real parts exceed 1/2 and the disk misses the pole at one. Euler summation of ζ through length ceil(4T) gives

    log^+ |ζ| ≤ 11d log T + O(log log T + 1)

on this disk: bound the finite series by O(T^(11d) log T), the integral correction by O(T^(11d)) and the tail by O(T T^(−1+11d)). At the center |ζ|≥1/ζ(1+d). Jensen at radius 12d bounds the number of zeros within 10d by O(d log T)+O_d(1), absorbing log log T for large T.

Choose a radius between 9d and 10d avoiding boundary zeros. Divide ζ by the disk Blaschke factors of all interior zeros with multiplicity. The resulting function H has no zeros there and the same boundary modulus. Its center modulus is at least the original center modulus. Harnack applied to log M−log|H|, for M an upper bound above on the modulus, gives −log|H|≤O(d log T)+O_d(1) within 5d. Each removed factor has modulus at least |s−ρ|/(20d) there, by the explicit disk factor R(z−w)/(R²−conj(w)z) in centered coordinates.

Choose a horizontal level h_j in [jd,jd+d/4] and a vertical abscissa σ_j in [1−2d,1−d]. Each can be chosen so the sum over local zeros of log^+(20d/|v−v_ρ|) is O(1) per zero **on average over the zero list**, where v is the chosen coordinate and v_ρ its corresponding projection. Indeed the integral average of each summand over the candidate interval is bounded by an absolute constant after scaling by d. Choose a point with sum no larger than the mean. This bounds the inverse on the whole corresponding line segment within 5d, including the connectors. No lower bound on pairwise zero spacings enters.

Use the rectangles [σ_j,1+1/log n] × [h_j,h_{j+1}] in the complex plane. All required segments lie within 5d of the j-th center for large n, and the upper horizontal is controlled by the next disk. Reflect below the real axis. Start with j=ceil(2/d), close the central gap by a single rectangle with left side 1−d, and stop with top H₀ between T and 2T. The central region is regular for small d by compactness, nonvanishing on Re s=1 and removability of the reciprocal at one. Thus throughout the required boundaries

    |D(s)| ≪_d T^(C₁ d) = n^(C₁ d²).

The two local Euler factors have bounded reciprocals there. Shared horizontal pieces cancel exactly when contours are summed. Remaining connectors join left sides and have real part at most 1−d.

By [Bellotti, Theorem 1.1](https://arxiv.org/pdf/2311.05136#page=2), the number of zeros to the right of 1−2d up to 2T in either direction is O_d(T^(C₂ d)) for an absolute C₂. Indeed the displayed exponent is O(d^(3/2)), and for fixed d the logarithms fit in T^d. Only occupied boxes contribute. Take C large enough for both bounds, then fix d small enough that c=C d²≤d/8.

## The two losses

For each occupied box the contour length is O(d), and |x^(s−1)| is bounded on I along it. The residue theorem gives a density bounded by O_d(n^c) **for the entire box**. Hence the total variation of λ is O_d(n^(1+2c)).

For any real endpoints n≤u≤v≤rn apply truncated Perron to D(s)(v^s−u^s)/s on 1+1/log n through height H₀. The error is O(1+n log n/T) uniformly. For each endpoint the nearest integers cost O(1), including exact equality, then the usual min(1,1/(H₀|log(x/k)|)) error sums harmonically near x. The rest follows by absolute convergence and |μ|≤1. Moving to the left zigzag crosses exactly the indicated residues. Their contribution is λ((u,v]) by integration. The vertical pieces and left connectors cost O_d(n^(1−d+c) log n), since the sum of their lengths weighted by 1/|s| is O_d(log T). The outer horizontals cost O_d(n^(1+c)/T). Therefore

    E = sup_{u,v} |(ν−λ)((u,v])| ≪_d n^(1−d+c+d/8).

Every row of K consists of the whole interval and one additional half-open interval, possibly empty. Replace the second measure first and then the first measure. Symmetry and the uniform discrepancy give

    |B(ν,ν)−B(λ,λ)| ≤ 2E (‖ν‖_TV+‖λ‖_TV)
                         ≪_d n^(2−d+3c+d/8) ≤ O_d(n^(2−d/2)).

In particular the large cutoff effects from [SignedPair182](SignedPair182.md) are not assumed small. This argument takes the unmodified weights from the start. All estimates are upper bounds on errors. No cancelled endpoint is allocated to another family.

## A second saving for every interaction involving high boxes

Take H=n^(3d/4). Remove every box whose entire range satisfies |Im s|≥H, leaving only boxes with heights at most H+2d. For each removed box the primitive on any (u,v] in I has integrand D(s)(v^s−u^s)/s. It is bounded by O_d(n^(1+c)/H) along the contour. The sum of absolute primitive bounds over removed boxes is O_d(n^(1+2c)/H). The total of the individual variation bounds for all boxes is O_d(n^(1+2c)). Apply the two-interval estimate in a high coordinate. Sum first over all ordered pairs with the first box high, then over pairs with first low and second high. Even the sum of absolute values of these grouped interactions is

    O_d(n^(2+4c)/H) = O_d(n^(2+4c−3d/4)) = O_d(n^(2−d/2)).

This includes mixed terms and both copies of each low-high pair. There is no extra factor for the number of poles within one box. The same error exponent therefore holds with only the low boxes retained. Their number of ordered interactions is O_d(n^(2c)), with 2c≤d/8. Low here still means a growing range.

## Relative frequency supplies a second denominator

For s,t on these contours put M=1+max(|Im s|,|Im t|), Δ=|Im s−Im t|. The full kernel has a boundary contribution in addition to the difference-frequency term.

To check this, take |Im t| maximal by symmetry. The constant term is ((r^s−1)/s)((r^t−1)/t). Integrating the strip first in v adds exactly

    [ r^t ∫₁^(2/r) u^(s−1) du − ∫_(3/2)^r u^(s−1) du
      + 2^t ∫_(2/r)^r u^(s−t−1) du − (3/2)^t ∫₁^(3/2) u^(s−t−1) du ] / t.

The pure u^(s−1) terms are bounded by a constant times 1/(|s||t|), which matters when s has small height.

Precisely, the formula gives

    |J(s,t)| ≪ 1 / (|s||t|) + 1 / (M (1+Δ)).

Indeed the mixed integrals have the trivial bound and the endpoint bound from division by s−t. When both heights are comparable and large, opposite orientations cost O(M^(−2)) while equal orientations can cost O(M^(−1)). For very different heights one must retain the first term. Indeed set s=1 and t=1+2πik/log r with nonzero integer k. Then r^t=r. As |k| grows, t J(1,t) tends to (r−1)² + (2−r) − (r−3/2) = 15/2−4r > 0. Thus a bound by the difference term alone would be false. These are contour integrand bounds, with no assertion of an absolutely convergent series of individual residues. In particular the estimates do not justify separating almost coincident poles. The grouped proof uses fixed-width projected logarithm averages, not a minimum pair spacing.

## What still has to change

The earlier [detour estimate](LocalDetours.md) gives O_b(n² exp(−b (log n)^(3/5)/(log log n)^(1/5))) for fixed 0<b<0.28926 by hand. This reduction does not improve it. For one fixed admissible d the missing estimate is a uniform O(n^(2−η)) for the **sum** of box interactions, with some η>0 independent of n. That would give the first milestone with saving min(η,d/2). Conversely any such saving on W₀ transfers back with the same cap. The error is far too large to infer a linear bound.

The box count alone cannot supply this estimate. Even a single formal real pole at 1 with residue one gives density one and B≥(r−1)²n². D actually vanishes at 1, excluding this control. The unresolved issue is how the actual near-one poles are constrained beyond the classical zero-free region. The next test is whether the signed low-box sum can be controlled when many boxes have nearly the same sum of ordinates. The primitive estimate by itself degenerates at low heights. No pole is asserted to exist in these boxes.

**Scope.** Lean and leanchecker on Nucleus verified seven elementary lemmas for row errors, two successive replacements, finite box bounds, the ordered quadratic expansion, primitive and exponent arithmetic. The contour construction, density input and transfer to the real band are a hand proof for review. The numerical script tests synthetic coalescing poles and integer edge conventions only. The previous conditional leading-line theorem is separate.
