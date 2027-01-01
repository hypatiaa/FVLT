# Four quarter turns on the frequency diagonal

[ShiftPen](ShiftPen.md) · [LabelSix](LabelSix.md) · [LabelTail](LabelTail.md) · [Lean](BlockPen.lean) · [Nucleus replay](BlockPen.log) · [Discrete test](blocks220.py) · [Data](blocks220.csv)

**Hand theorem.** The running fourth moment of the restricted Möbius walk can be tested using only Fourier quadruples with sum zero and **no zero proper subsum**. Each slot uses the same residue 1 modulo 4, including negative frequencies. There are O(log³(2H)) frequency tuples, with an absolute bound on the sum of absolute coefficient weights. The truncation cost is O(H) against the H² budget. This changes the representation. It gives no unconditional improvement in the arithmetic exponent.

## Boundaries before phases

Use real 2≤X≤Y, 1≤H≤X^(2/3), U=√3 X. Put f(x)=μ(x) for integers coprime to six and zero otherwise. Let B be the maximum of one and the supremum of the L⁴(dy/X) norm of the sum on (y,y+H], divided by √H, using windows contained in (X,U]. Let B₀ use all real starts and zero the sites outside (X,U]. Both suprema run over X,H. Then

    B ≤ B₀ ≪ B.

Here is the endpoint proof. For H≤U−X let P(t) sum f on (X,t]. For an interval I of length r between 1 and H in [X,U], Jensen and integration over the distance between two arguments give

    ∫_I |P−mean_I P|⁴ ≤ (2/r) [X + X B⁴ ∫₁ʳ h² dh] ≪ X B⁴ r².

For h<1 the difference costs at most one. The L⁴ bound is only used on contained windows. For nested halves sharing an endpoint the means therefore differ by O(X^(1/4) B r^(1/4)) by Hölder. Sum the geometric series until length below one, where the endpoint value differs by at most one. Thus ∫_I |P−P(endpoint)|⁴ ≪ X B⁴ r² for either endpoint. Taking r=H handles both partial windows by translating the varying end. H>U−X is confined to bounded X and costs an absolute constant. This argument also works at each restricted width exponent. The unit bound and B≥1 matter. For example an unrestricted mass M at X+ε with 0<ε<1 lies in contained windows on a start set of length at most ε, but in padded windows on a set of length H. Taking M arbitrarily large and ε arbitrarily small defeats a comparison with an absolute constant. This is why we stop the halving at unit scale.

Take the continuous taper K of [ShiftPen](ShiftPen.md), extended by zero, d=1/10000, k=ceil(3 log₂(2H)). It is the indicator of (0,1−d] convolved with normalized boxes of widths d/2 once and d/(2k) repeated k times. For each ordered tuple of four distinct sites in (X,U] require that no pair share a prime above H^β, β=7/8 for H≤√X and 1/2 otherwise. Let A(x) be the sum over four distinct prime labels q_j dividing their respective sites x_j, above max(13,(log X/100)²), of

    ∏_j f(x_j) log q_j / log X.

Let D be the integral over all starts with dy/X of the sum of A(x) ∏ K((x_j−y)/H) over those tuples. Then

    max(1,sup D/H²) ≍ B₀⁴.

For clarity, this uses the proof of ShiftPen with B₀ throughout, not an assertion that the two added ends of a signed test have favorable sign. The details of the change are as follows.

* Every nonempty window starts in (X−H,U), of length ≤2X. Translation preserves the full measure. The two lost strips cost at most 0.02 B₀√H+O(1) in norm. Short lengths below one have bounded norm. Division by a divisor D₁ sends the fixed site band exactly to (X/D₁,U/D₁], with the same normalized start measure, so all child recurrences apply to padded sums. Child scales below two are bounded cases.
* In [LabelTail](LabelTail.md) the residue count still uses an interval of starts of length O(X/D₁) at each scale. On the active support for large X, y≥X−H≥X/2, so the log replacement still costs O(MH/X) for M=H/D₁. In [PairCover](PairCover.md) each physical site still meets starts of length at most H. Clique sizes, marked divisor counts and mixed triangle and cycle estimates retain their bounds, since sites are only removed. For signed row norms use the padded child recurrence above. These are all uses of the start domain in the graph and coefficient estimates.
* Consequently the six-turn projection and the same two contradictions in ShiftPen apply. On divergent records the real normalized norm is at least 0.94, with row upper limit 1.04. At exponent 1/10000 the initial margin exceeds 0.07 before a perturbation below 0.06. At each extension t to min(2/3,2t/(1+t)) the earlier padded supremum is negligible relative to the new one if the comparison fails. For √H<D₁≤H one has H/D₁≤(X/D₁)^t. The remaining normalized row-square norm is at most 1/18, giving margin above 0.45. The upper estimate follows from the same joint norms. Thus the hand comparison uses neither the target bound nor any statistical assumption.

## One owner and a quarter turn

Partition the band from X into right-closed blocks of length H, clipping the last one. Assign each tuple to the block of its smallest site. Keep only tuples lying in that block and its immediate successor, allowing an empty successor. All others have span greater than H and vanish. No matching capacity is assigned by summing correlations. Each ordered tuple has one owner.

For owner block (a,a+H] use starts [a−H,a+2H). This covers the entire support. Every u=(x_j−y)/H lies in (−2,3]. Extend K by the rule

    Q(u+3)=i Q(u),    Q(u)=K(u) on [0,3).

On (−2,3] this equals the original zero extension, including the endpoints since K(0)=K(1)=0. Four factors give i⁴=1. There is no conjugation. The product is periodic in y with period 3H.

Write r=m+1/4 for integer m. Expanding the ordinary period-three function Q(u) exp(−2πiu/12) gives Q(u)=Σ b_m exp(2πiru/3). With sinc(t)=sin(t)/t continued at zero,

    b_m = (1−d)/3 exp(−πir/3) sinc(πr(1−d)/3)
          · sinc(πrd/6) sinc(πrd/(6k))^k.

This follows by integrating each box. The physical pen is exp(π i s x) with s=(4m+1)/(6H). At x=qb it acts on b with frequency qs and the supported fresh-prime sign is −f(b). The quarter turn is a choice of extension, not a postulate about Möbius phases.

Integrating the four factors over the full start period kills all terms except

    m₁+m₂+m₃+m₄ = −1,     equivalently Σ (4m_j+1) = 0.

Any one, two or three numerators sum to 1, 2 or 3 modulo four respectively. In particular no two are opposites. Even the constant weight on the original support can be encoded by shifted frequencies. The converse reconstruction above explains why excluding zero frequencies alone cannot prove cancellation.

## Finite test

Take L=ceil(12k/d). Define D_L as

    (3H/X) Σ_owned A(x) Σ_{|m_j|≤L, Σm_j=−1}
                      (∏ b_{m_j}) exp(π i Σ (4m_j+1)x_j/(6H)).

Use the real part for comparison. There are at most (2L+1)³ modes per tuple. The wide box gives |b_m|≤min(1/3,6/(π² d |r|²)), hence a uniformly bounded absolute sum for fixed d. This also justifies the Fourier expansion by absolute convergence and uniqueness. The other boxes give

    |b_m| ≤ (π|r|)⁻¹ (6k/(πd|r|))^k.

Summing both tails by integration from L−1/4≥L/2 bounds the uniform error by 2/(πk)·(12k/(πdL))^k ≤ 2·2^(−k) ≤ 1/(4H³). Each truncated factor has modulus at most two. There are N≤2X/H blocks, at most (3H)^4 tuples per block, |A|≤2^4 by the log shares, and integration length 3H. Telescoping the product therefore gives

    |D−D_L| ≤ 62208 H,     max(1,sup Re D_L/H²) ≍ B⁴.

For exact quadrature of this polynomial take more than 4L+1 equally spaced starts in the period. The frequency in period units is Σm_j+1. A nonzero multiple of the sample count cannot occur. For the full infinite series or sharp lattice sampling this argument would fail.

## What a pair sees

There is a second exact reading of the infinite diagonal. Fix an owner and let

    P_l(x,z) = Σ_{m+n=l} b_m b_n exp(2πi [(m+1/4)x+(n+1/4)z]/(3H)).

This is the coefficient of exp(−2πi(l+1/2)y/(3H)) in the two-slot product. That product is real on the owner interval and changes sign after translation by 3H, so it is real everywhere. Integrating against the conjugate basis on the owner interval gives

    P_{−1−l}(x,z) = conjugate(P_l(x,z)).

Thus the four-slot diagonal for each owned tuple is precisely

    Σ_l P_l(x₁,x₂) conjugate(P_l(x₃,x₄)).

This symmetry applies to the full series. It need not hold termwise after truncating the individual slots. For unrestricted quadruples in one fixed two-block box with arbitrary real site weights w, summing the displayed identity with product weights gives a sum over l of |Σ_{x,z} w(x)w(z) P_l(x,z)|². With ownership, prime distinctness and gcd tests, the two pair indices are coupled. One cannot replace their sum by this unrestricted square. This explains exactly how a power-like contribution survives the absence of opposite single frequencies. Even the unrestricted all-positive example on a full two-block box gives order H⁴ after averaging over the local period, by the plateau of K on [d,1−d] for starts in the first block. Its frequency support obeys the identical rule.

## What is still needed

The signed sum Re D_L ≤ C H² uniformly is a reformulation of the open running moment test. No principal window, RH, GRH or independent cancellation was used. The truncation estimate saves one power relative to H² only on the error. The next question is whether splitting the four numerators into two pairs of opposite **totals** gives a signed estimate using their prime-labelled cofactor restrictions. The totals are 2 modulo four, never zero. An absolute bound that silently assumes square-root size for individual rows would be circular.

## Checks

Lean and leanchecker on Nucleus verify seventeen declarations covering support, ownership, phase and residue algebra, the scalar error budget, finite root filtering and unrestricted pair factorization. The integral comparison, graph estimates, Fourier convergence and transfer are hand arguments. The finite root lemma requires a nontrivial root whose specified power is one. The no-alias lemma uses a general bound 4L and may be applied with L enlarged by one and sample count above 4(L+1), or directly use divisibility and the sharper bound 4L+1 above.

Run python blocks220.py > blocks220.csv with NumPy. This separate control uses integer starts and the sharp indicator of 1 through H on N=3H samples. For each sorted site set the exact number of starts is max(0,H−span), checked against the cyclic count. Only tuples with a valid label assignment are tabulated, and weights include 24 orders. Fourier coefficients use m from −N/2 through N/2−1 shifted by 1/4. Ordinary polynomial convolution extracts Σm=−1 separately from the other sums congruent to −1 modulo N. Adding all these contributions recovers the sharp integer-start sum. Site signs are also shuffled on the same support, breaking the parent sign law. Counts are exact, logs and Fourier values are floating, and the unnormalized totals are rounded to nine decimal places. Zero displayed error means agreement at this precision.

At X=900,H=48, of 253714 owned sets with valid labels, 56599 have positive overlap. The actual strict diagonal is approximately −49700.959−2.601i and the aliases add −29.404+2.601i. The resulting real sum is approximately −49730.363 versus −7159.112 under the shuffle. At X=2000,H=60 the actual sum is smaller in magnitude than the shuffled one. Neither the discrete tests nor their ordering give a uniform gain.
