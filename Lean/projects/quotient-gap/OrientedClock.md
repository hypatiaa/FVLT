# Directed Vernier pairs and an exact six-sector Fourier lattice

**Status.** Arbitrary disjoint deletions fail even with identical directed pair steps. On the actual population a global Fourier construction preserves every ordered product decision. The entire high-frequency tail costs at most twice the occupied population. The low modes together with the total square remain open. No original form estimate, principal-window bound, RH or GRH is used.

Take integer n ≥ 1. The labelled sites are squarefree a in (n,√3 n] coprime to six. Keep a site once with g(a)=μ(a) or zero after deletion. Put M=Σg, D=Σg² and

    W(g) = M² + Σ_{a,b} g(a)g(b) [3n² < 2ab ≤ 4n²].

The sum is ordered and includes the diagonal. At either boundary equality contradicts coprimality. The [area formula](GlobalSlope.md) accumulates signed determinants, and the [shared price](SharedPrice.md) bounds the absolute value per triangle.

## What survives orientation

Use squarefree t coprime to 6·7·11·13·83·97 in [0.0132n,0.0134n]. Choose either (77t,83t) or (91t,97t). Both have endpoint signs (μ(t),−μ(t)) and directed step +6t from first to second. In particular the direction from positive to negative also agrees across choices. The four bands do not intersect, each multiplier is injective, and all endpoints lie in the full population. The largest product involving a low site is below 1.5n². The high block of 1+strip has rows (1,2) and (2,2) by the endpoint inequalities in shift.

By the same elementary square sieve as in [SharedPrice](SharedPrice.md), a positive proportion of the t interval qualifies. In detail, for fixed modulus P above and length H=n/5000 count Hφ(P)/P+O(P) coprime integers. Primes outside P with p² dividing t remove at most Hφ(P)/P times Σ_{j≥5}1/j² plus O(P√n), and that sum is at most 1/4. Pick the more numerous sign separately at each n and split 2k such t into two equal batches, with k proportional to n. Each choice deletes two batches of disjoint pairs, one choice per batch. The deleted self-forms are 0,−k²,−k²,−4k² respectively because a low pair interacts with no candidate pair and a high pair contributes −1 against each high pair. Expanding against the same full background cancels the linear terms in

    W00 − W10 − W01 + W11 = −2k².

Thus at least one absolute value reaches k²/2. This obstructs a bound based just on disjointness and directed steps. Absolute location, relative phases and the merge triangles can change. Total span here is quadratic. The specific refresh policy is not contradicted.

## Return to the proof sources

In the candidate GLn source, [le_integral_crossing and crossings_of_bezout](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Orbits/Integrals.lean#L76-L120) retain a shifted correlation, separate quadratic costs and require an aggregate inequality before choosing the gain. [weilBound_of_flows](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/Theta/WeilInequality.lean#L9-L35) keeps the integrated mass square. The transferable step is to preserve where each shift acts and control the complete correlation together. No transfer of their aggregate hypothesis or conclusion is asserted.

## Construction from the product formula

Set h=log(4/3)/2 and z(a)=log(a/(3^(1/4)n))/h. Then −2<z<2 since (4/3)^4>3. The strip is exactly |z(a)+z(b)|<1. We need only the order of the fractional parts of the sites and their reflections.

1. Take q a power of two strictly above twice the original site count plus two. Use N=6q. Freeze the same grid for all survivor choices.
2. Sort the distinct fractional parts of z and −z jointly. Assign increasing integer ticks F(r) within [0,q), with F(0)=0 and F(1−r)=q−F(r) for r>0. Use q/2 for 1/2. For L distinct fractions below 1/2 and above zero, use floor(jq/(2(L+1))) for ranks j=1,…,L. There is room since L is at most the original site count.
3. Put J(a)=q floor(z(a))+F(frac z(a)). This extends on the ranked set to an odd map commuting with integer translations up to scale q. The fractions can be ranked exactly by exponentiating in base 16/9. Indeed (16/9)^z=a⁴/(3n⁴). Use rational comparisons only. No integral z occurs since the 3-adic valuation of the right side is odd and that of an integral power on the left is even.
4. Compare z(a) against both ±1−z(b). Order preservation proves the exact equivalence with |J(a)+J(b)|<q. There is no wrap alias because |J(a)+J(b)|<4q and N−q=5q. Occupied sites have distinct ticks modulo N.
5. Keep the original site label separately. Build the frequency divisor lattice as in [Atom from Fourier](AtomFromFourier.md) using d=N/gcd(k,N), with prime-labelled edges. The new addresses belong to the clock, distinct from the prime factorization of a.

## Signed Fourier formula

Write H for the periodic indicator of |j|<q with half weight at ±q, never sampled by a site pair. Its unnormalized transform at zero is 2q. At k≠0 the two adjacent Dirichlet kernels averaged at radii q−1 and q give

    Ĥ(k) = sin(πk/3) cot(πk/N).

Thus an active nonconstant mode has 3∤k, equivalently conductor d=3·2^j with j from 0 through 1+log₂ q. All other nonconstant conductors vanish. This is a statement about the mask. The signal itself can vanish on more modes.

Put G_k=Σ g(a) exp(−2π i k J(a)/N), s_k=0,1,1,0,−1,−1 periodically starting at k=0, w_k=(√3/N)cot(πk/N). Fourier inversion and pairing conjugates yield

    W = 4M²/3 + Σ_{1≤k<N/2} w_k s_k Re(G_k²).

The sum of positions produces a square, whose real part is the difference of squared quadratures. Replacing it by energy discards orientation. This expands the original form once. Frequency channels are not additional matchable copies.

For q≤k≤N−q the absolute unpaired mask multiplier is at most 3/2, hence at most 2. Parseval gives Σ|G_k|²=ND. Consequently the absolute high contribution is at most 2D ≤ 2n, uniformly for any deletions. This controls only the high modes.

## A concrete remaining test

For 1≤j<q put P_j=4M²/(3w₁)+Σ_{k=1}^j s_k Re(G_k²). The entire low part including the constant is

    w_{q−1} P_{q−1} + Σ_{j=1}^{q−2} (w_j−w_{j+1}) P_j.

An independent sufficient estimate is |P_j| ≤ C n √j simultaneously. Indeed w_j ≪ 1/j and w_j−w_{j+1} ≪ 1/j² by differentiating cotangent and using sin(πx/N) ≥ 2x/N on the half interval. The resulting series converges. This prefix condition is unproved. It asks for more than one weighted sum. Ordinary additive exponential sums in a do not apply directly to the nonlinear ranks J(a). A bound on the refreshed g alone also needs the change back to the undeleted form controlled if the latter is the goal.

## Checks and limits

[Python](clock_check.py) uses exact integer row boundaries and rational ranks. The FFT, prefix ratios and high/low columns in [the table](clock.csv) are numerical. The mixed column checks the alternative removals on the original band and is repeated on refresh rows. Zero-sized batches are vacuous. FVLT RamanujanSpectrum on 2H at N=48 gave positive full energy exactly at 1,3,6,12,24,48. Full energy was 62 versus 27 in the gcd-class projection.

[Lean](OrientedClock.lean) and [replay](OrientedClock.log) cover translated product inequalities, the four-way algebra, rank and cut comparisons, phase and triple identities, the conditional finite tail inequality, summation by parts and transfer. The sieve, clock construction, Fourier inversion, Parseval specialization and asymptotic deductions are hand arguments. No global arithmetic estimate is claimed.
