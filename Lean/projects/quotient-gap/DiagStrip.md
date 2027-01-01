# Diagonal shifts at linear cost

[PhasePair](PhasePair.md) · [TwinMean](TwinMean.md) · [Lean](DiagStrip.lean) · [Nucleus replay](DiagStrip.log) · [Finite test](diag236.py) · [Data](diag236.csv)

**Independent hand estimate.** The diagonal permits a growing shift scale H=floor(X/L) at total cost O(L). The corresponding frequency strip has half width 1/H in turns. In particular when L is comparable to X^(2/3), this width is of order X^(−1/3). PhasePair's separate axis estimate costs O(LH) at the same scale. Here only the sum frequency is restricted. The transverse frequency remains free.

## Actual crossing and mask

Use [TwinMean](TwinMean.md) at X sufficiently large, X^0.665/4 ≤ L ≤ 2 X^(2/3), 0≤l,u≤L, X≤b−l≤b≤b+u≤2X and 0≤T≤X^0.080. For the signed crossing U(T) on (b−l,b] times (b,b+u], the sites have weights μ restricted to integers coprime to six and the reduced distance (y−x)/gcd(x,y) is ≤T. Write x=mr, y=ms with m=gcd(x,y), t=s−r. As in [PhasePair](PhasePair.md), after removing the upper r cutoff,

    U(T) = ⟨A,K⟩/(2ζ(2)) + O(X^0.663),
    A(r,s) = 1_{gcd(r,s)=1} w(r) w(s),
    w(r) = μ(r) 1_{gcd(r,6)=1} ∏_{p|r} p/(p+1),
    K(r,r+t) = 1_{1≤t≤T} F_t(r),
    F_t(r) = length( ((b−l)/r,b/r] ∩ (b/(r+t),(b+u)/(r+t)] ).

Extend by zero at nonpositive coordinates. The error uses the density calculation only. The following estimate for K holds for every finite T, even beyond the density transfer's range. Translate K alone, holding A fixed. In particular gcd(r+j,t) may change. No translated copy receives endpoint capacity. Each original product is counted once.

## A summable curvature estimate

For t≥1, put S=l+u. A zero length makes the claim trivial. Set a=(b−l)t/S, m₀=floor(a), so m₀≥Xt/(2S)≥1 for large X. For r≥m₀ write F_t(r)=N(r) q(r) where

    q(r) = 1/[r(r+t)],
    N(r) = max(0, min(l(r+t), ur, bt, Sr−(b−l)t)).

This follows by subtracting each lower endpoint from each upper endpoint before taking the minimum. All values through m₀ vanish. Index the sequence from m₀ by i≥0. N₀=0 and 0≤Nᵢ≤iS. On [a,∞) the minimum of the four affine functions is concave, nondecreasing with slopes in [0,S]. Thus all increments lie in [0,S] and those starting at index 1 decrease weakly. The absolute sum of forward second differences from index 0 is at most 2S, including the potentially shorter first increment. The positive decreasing sequence q is convex as a product of two positive decreasing convex reciprocals.

For three successive values x,y,z of N and p,q,s′ of the reciprocal factor, the discrete product rule gives

    |zs′−2yq+xp| ≤ |z−2y+x|q + S(p−s′) + y(s′−2q+p),

Summing these three charges gives at most 2S q₀, 2S q₀ and S q₀ respectively. The last uses the exact Abel sum

    Σ_{0≤i<n} (i+1)(qᵢ−2qᵢ₊₁+qᵢ₊₂) = q₀−qₙ−n(qₙ−qₙ₊₁) ≤ q₀.

The crossing from index −1 costs at most S q₀ and all earlier terms vanish. Consequently

    ‖Δ² F_t‖₁ ≤ 6S q₀ ≤ 192 L³/(X²t²).

For an integer j≥1 the centered second difference of step j is the sum of j² translates of the forward unit second difference, by telescoping twice. For D_j averaging the simultaneous translations by (j,j) and (−j,−j),

    ‖K−D_j K‖₁ ≤ 96 j² L³/X² Σ_{t≤T} 1/t² ≤ 192 j² L³/X².

This includes all shifts crossing zero. There is no terminal distance charge because the distance never changes. A single diagonal translation instead has the elementary upper bound O(j L²/X Σ 1/t), since Σ|Δ(Nq)|≤2S Σ q ≪ S/m₀ by the product rule and summation by parts. The paired estimate removes that harmonic factor at j≈X/L.

## A narrow strip with no loss in order

Use the even sinc-fourth probability weights of PhasePair, p_j proportional to sinc(j/(2H))⁴. Their second moment is O(H²) by splitting the sum at H and summing the j^(−2) weighted tail. Write D_H* for the weighted average of D_j. Thus

    U(T) = ⟨A,D_H* K⟩/(2ζ(2)) + O(X^0.663 + H² L³/X²).

For the original pen exp(π i v r) write α=v/2 in turns, and similarly β for s. With both signs positive the phase increment is j(α+β) turns. By the fourfold convolution calculation in PhasePair, the transformed kernel vanishes unless the distance of α+β to an integer is ≤1/H. With the second rotation reversed this is a difference frequency. The physical lag mt is distinct from these two cofactor coordinates. This does not estimate a new nonzero physical phase.

Taking H=floor(X/L) costs O(L). More generally the portion t≥D≥1 costs O(H² L³/(X²D)) by the inverse-square tail, so H=floor((X/L)√D) is affordable for that portion alone. These are alternative choices, with no repeated spending. A fixed-width PhasePair square filter can also be imposed at additive O(L) by contraction. The full retained pairing being O(L) is equivalent in both directions to U(T)=O(L) in the stated range. A bound on an arbitrary sharp frequency projection does not follow.

## Unequal shifts can really lose a logarithm

Here is a separate hand counterexample for bounded weights, not for μ. Set l=u=L, b inside the band, L comparable to X^(2/3), T=floor(X^0.08). Compare K(r,s) with K(r,s−1) against the same coprime mask and a product w(r)w(s). For each dyadic integer M between a sufficiently large constant and T, take disjoint shells [2Mb/L,3Mb/L). Partition each into consecutive blocks of M integers, discarding incomplete ends. Assign one independent fair sign per block and zero elsewhere. This finite averaging proves existence and assumes nothing about actual arithmetic.

Only pairs inside the same block survive expectation. For 1≤t<M in such a block the overlap is bt/[r(r+t)] because both (b−l)t≤lr and bt≤ur. At distance zero it vanishes. Hence K(r,r+t)−K(r,r+t−1)=b/[(r+t)(r+t−1)] ≫ b/(Mb/L)². No pair with t≤0 contributes. Each block has ≫M² coprime increasing pairs uniformly in its starting integer. Indeed a shared prime must be ≤M and the excluded fraction among all ordered pairs is at most Σ_{2≤d≤M}(1/d+1/M)² ≤ 3/4+O(log M/M) by integral comparison. Diagonal pairs cost at most M. There are ≫ b/L blocks per shell, giving ≫ L per shell and ≫ L log T overall for some assignment. This proves the failure of a uniform O(L) one-sided estimate even with product weights and coprimality. It cannot be applied to disprove a Möbius estimate.

## Verification and open question

Ten Lean declarations on Nucleus cover overlap algebra, the discrete product estimate, Abel accounting, convex products, integer translation, inverse-square comparison, scaling and the pen phase. The sequence estimates, counterexample, Fourier support and arithmetic transfer are hand arguments. No RH, GRH, principal window or original cancellation estimate enters.

Run python diag236.py. The 48 rows sample 1≤r≤R and evaluate both shifts beyond the observation boundaries. Kernel variation includes r from 1−J. Kernel and weights are scaled by 10⁹ with downward magnitude rounding at each prime. Divide raw and oneway by 10²⁷, paired2 by twice that, variation1 by 10⁹ and variation2 by twice 10⁹. The script checks the numerator identity, the per-distance curvature charge with rounding allowance, and both signed error bounds. At X=110592, b=191166, T=24, J=1 the measured paired variation was 0.181 versus 15.821 one-way. These finite diagnostics do not verify the infinite filter.

The estimate is geometric and still holds for positive arrays. Next isolate the coprime, signed lag correlations inside the strip. Prime reversals must control their combined mass including the constant response. The ranked hit bound, W and independent square-root cancellation remain open.
