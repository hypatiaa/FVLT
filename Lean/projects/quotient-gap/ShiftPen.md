# Shifted windows and the Fourier pen

[LabelSix](LabelSix.md) · [LabelTail](LabelTail.md) · [Lean](ShiftPen.lean) · [Nucleus replay](ShiftPen.log) · [Edge test](pen219.py) · [Data](pen219.csv)

**Hand theorem.** One can test the running fourth moment with a fixed physical mask and only O(log(2H)) Fourier modes per slot, of uniformly bounded total absolute coefficient weight. The error from truncating the taper is at most 2048H in the ordered fourth sum. The comparison from sharp to tapered tests is in running maxima, not an additive approximation to each sharp sum. The remaining signed estimate is open.

## The physical test

Use [LabelSix](LabelSix.md) throughout. For 2≤X≤Y and 1≤H≤X^(2/3), integrate over X≤y≤√3 X−H with dy/X. Write f for Möbius on integers coprime to six and zero otherwise, S for its sum on (y,y+H], B=max(1,sup ||S||₄/√H). Keep four ordered distinct sites in this interval. No pair may share a prime above H^β with β=7/8 for H≤√X and 1/2 otherwise. At x choose a prime q dividing x above max(13,(log X/100)²) and use v_q(x)=f(x) log q/log X. Require all four chosen primes distinct. These conditions are fixed before any averaging.

For a real weight J let F[J] sum the products of the four v_q(x) J((x−y)/H) over those choices. Set E[J]=max(1,sup ⟨F[J]⟩/H²) over the same scales. Only an upper bound is required. For d=1/10000 take any probability law on [0,d] depending only on X,H and put

    K(u) = average_a 1_{a<u≤a+1−d}.

Then E[K] ≍ B⁴ with absolute constants. Expanding the product averages four independently shifted slots with the same law. In cofactor coordinates each slot x=qb has start (y+aH)/q and length (1−d)H/q. There is still one shared y. This is a deterministic integration identity. There is no statistical hypothesis on the cofactor signs. Log shares partition the available prime weight, with no matching or reuse of physical capacity.

## Proof of comparison

Here are the details needed to apply the hand proofs in LabelSix and LabelTail. Use the original H for every threshold, scale induction and mask. Let S_K be the tapered f sum. Translation of y preserves dy/X and the shifted interval stays admissible. Each omitted edge has length at most dH. At lengths below one the absolute cost is at most one. Minkowski gives

    ||S_K||₄ ≤ B√H+1,    ||S−S_K||₄ ≤ 2√d B√H+2.

For the fields T,T′ and conflict rows t_p,t′_p of LabelSix multiply every site coefficient by K. The old upper bounds persist. Indeed on each translated interval, at every divisor scale D the starting variable becomes (y+aH)/D with measure normalized by X/D and length at most M=H/D. Use B√M for a child of length at least one and cost one otherwise. The child recurrence divides the translated endpoints together. The same bounds hold after averaging by Minkowski, including joint norms with the six turns. The small-label estimate of LabelTail acts on sums of the translated children, with unchanged log X and thresholds. Its log x/log X correction costs O(MH/X)=O(√M) on replacing log x by log y, followed by a 1+O(1/log X) factor. Labels above M still occur at most once among cofactors, and removing a repeated named prime costs at most one site in its conflict row. Thus ||T−S_K||₄ costs at most (0.04+o(1))B√H+O(√H). The normalized row upper limit remains 1.04 on divergent records.

In particular, the masked graph expansion of LabelSix still has error O(B²H²+B⁴H²/log(2H)). It applies directly to the resulting common field K W. The entry bound four, marked clique counts, power sum bounds and row norm bounds used there all persist. This gives E[K] ≪ B⁴. Applying a graph estimate separately to four unrelated masks would require another argument.

For the reverse inequality follow the same width stages as LabelSix, restricting both suprema at each stage. If B⁴/E[K] diverges take near records of B, so H and B diverge. In units B√H the limiting real norm s of T is at least 1−0.02−0.04=0.94. At exponent 1/10000 the real pair norm g in squared units satisfies s²≤g+1.04²·0.134. Hence 3g²−2s⁴>0.07. The auxiliary turn perturbation still costs less than 0.06 by the centered 0.002 bounds of LabelSix. This contradicts a normalized upper limit of zero.

For t advancing to min(2/3,2t/(1+t)), the earlier running bound is o(B) on such records. For √H<D≤H we have H/D≤(X/D)^t. Thus the conflict rows disappear in normalized units, as does the contribution of labels above √H to the sum of squared label rows. For the latter, labels above H cost O(H) in total squares by the site bound. The smaller labels give limiting normalized L² norm r≤1/18 for the sum of squares, since the same child bounds give (log H/log X)²/8+o(1). Cubic and quartic row sums vanish in their respective units by the convergent prime sums of LabelSix. The distinct-label polynomial therefore gives a lower limit at least s⁴−6rs²+3r²>0.45. This contradiction completes all fifteen extensions. No uniform bound on B was assumed.

## A finite Fourier instrument

Choose k=ceil(3 log₂(2H)). Use the law of the sum of one uniform shift on [0,d/2] and k independent uniform shifts on [0,d/(2k)]. The resulting continuous K vanishes at both endpoints and equals one on [d,1−d]. Periodize on [0,1] only for evaluating sites already inside the window. With sinc(t)=sin(t)/t continued at zero, integration of each box gives

    c₀ = 1−d,
    c_m = −d sinc(πmd) sinc(πmd/2) sinc(πmd/(2k))^k    (integer m≠0).

Indeed the combined center is 1/2, giving phase (−1)^m multiplying sin(πm(1−d))/(πm). The series converges absolutely and equals K by Fourier uniqueness (the Cesàro means convolve with the unit-mass kernel |Σ_{j<N} exp(2πiju)|²/N, whose mass away from zero tends to zero). The wide shift gives |c_m|≤min(d,2/(π²dm²)). Splitting at 1/d and comparing the tail with an integral gives Σ|c_m|≤1+2+4/π²<4.

Take L=ceil(4k/d) and J(u)=Σ_{|m|≤L} c_m exp(2πimu). The other shifts give

    ||J−K||∞ ≤ (2/(πk))(2k/(πdL))^k ≤ 2·2^(−k) ≤ 1/(4H³).

This follows by summing (πm)⁻¹(2k/(πdm))^k for positive m>L and doubling. There are at most (2H)^4 ordered tuples. Each has total absolute label weight at most 2^4 by log x/log X≤2. Telescoping the four factors with |J|,|K|≤2 gives |F[J]−F[K]|≤2048H. The normalized discrepancy is at most 2048/H. Hence E[J] ≍ B⁴ as well.

In the original pen each site uses s=2m/H and the moving origin contributes exp(−π i s y). A prime child x=qb uses cofactor frequency qs with sign −f(b) on supported sites. The total absolute coefficient weight of the four-mode expansion is below 256. Its constant term still contains the sharp test multiplied by (1−d)^4. A separate bound for every mode would thus assume the difficult case. The next test is signed coupling at fixed total frequency m₁+…+m₄, retaining the moving mask and the zero-total-frequency sector. The cost saved here concerns the taper tail only. No exponent gain for the arithmetic sum, hit count or W(g) follows yet. No principal window, RH or GRH is used.

## Checks and costs

Lean on Nucleus checks interval inclusion, cofactor transport, edge arithmetic, two margins, truncation arithmetic, telescoping and the final scalar budget. The analytic comparison, graph input and Fourier argument are hand proofs. Run python pen219.py > pen219.csv with NumPy. Inclusion-exclusion for the volume of a clipped box gives the exact rational left-edge values in units of d. Floating sums are checked against the truncation allowance plus 1e−12 rounding tolerance. An initial pure 1e−12 test failed at H=1 (error about 1e−6 at zero), as the finite series need not vanish at the edge. At H=10000 the cutoff is already 1720000. This is an asymptotic reduction with a large constant. The data test the taper only.
