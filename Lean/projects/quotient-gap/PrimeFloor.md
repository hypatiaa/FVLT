# The prime children cannot be peeled off

[OneSibling](OneSibling.md) · [CrossHalf](CrossHalf.md) · [BlockPen](BlockPen.md) · [Lean](PrimeFloor.lean) · [Nucleus replay](PrimeFloor.log) · [Python](prime225.py) · [Integer table](prime225.csv)

**Independent lower bound and necessary compensation.** Return to the unweighted padded fourth moment underlying CrossHalf. In this representation the sum over all ordered distinct quadruples with at least two prime sites has a positive lower bound of order H⁴/log⁴ X for H/log² X tending to infinity. This already includes the negative three-prime term. A separate O(H²) upper estimate for this family is false. The exactly-one-prime sector must compensate on the larger scale if the whole moment is affordable. No corresponding claim about a subfamily after applying the CrossHalf masks follows from this change of representation.

## Exact accounting

For real X≥2 and 1≤H≤X^(2/3), use windows (y,y+H] intersected with (X,√3 X]. Keep squarefree integers prime to six. Let p be the number of primes, n the number of supported composites, c the signed Möbius sum of these composites and J=ceil H. Then n+p≤J. The zero-frequency reading of the original pen exp(π i s x) is S=c−p since prime children of 1 have orientation −1. The label is physical primality, not a choice from several divisors. Nonzero Fourier turns are outside this estimate.

For m sites with signs ±1 summing to s the ordered distinct pair, triple and quadruple sums are

    s²−m,   T(s,m)=s³−(3m−2)s,   Q(s,m)=s⁴−(6m−8)s²+3m(m−2).

Start empty. Appending sign a adds twice a times the old sum to the pair, three times a times the old pair to the triple, and four times a times the old triple to the quadruple. This proves the formulas by induction using addPair, addThird and addSite. Hence the contributions N0 through N4, indexed by the exact number of primes, are

    Q(c,n),  −4p T(c,n),  6p(p−1)(c²−n),  −4p(p−1)(p−2)c,  p(p−1)(p−2)(p−3).

Their sum is Q(S,n+p). These are disjoint classes, with falling factors enforcing distinctness. Counting correlations gives no matching capacity between windows.

## The sign constraint

Put A=N2+N3+N4. Completing the square gives

    3A = p(p−1) [2(3c−p+2)² + (p−2)(p−5) − 18n].
    3A ≥ p⁴ − 18Jp²,      6A ≥ p⁴ − 324J².

The second line uses p(p−1)≥0, n+p≤J and (p²−18J)²≥0. The loss term matters in sparse windows. Also for |s|≤m≤J and integral m≥0,

    s⁴ ≤ 2Q(s,m)+42J²,      Q(s,m) ≤ s⁴+11J².

These follow by completing the square in s² and using m≤m². In particular a uniform upper estimate on the full integrated Q at scale H² is equivalent in both directions to the padded fourth moment bound. Applying the lower inequality to the composite sector gives

    p⁴ + 3c⁴ ≤ 6Q(S,n+p) − 6N1 + 450J².

Thus even allowing N0 to join A cannot independently eliminate the large term. This does not say that N1 is negative at each start.

## From local counts to a uniform lower bound

Integrate over X−H<y≤√3 X with dy/X, denoting the integral by brackets and the total measure by b=√3−1+H/X. Each supported prime belongs for length exactly H. Thus with P the supported prime count in the whole band,

    ⟨p⟩=HP/X,     ⟨p⁴⟩ ≥ (HP/X)⁴/b³.

Integrate the tangent inequality at ⟨p⟩/b. This finite estimate needs no analytic theorem. The only external asymptotic input is the ordinary unconditional prime number theorem π(t)~t/log t (also implied by the fixed-modulus input cited in [ActiveTwist](ActiveTwist.md)). It gives P~(√3−1)X/log X. No short-interval prime asymptotic or favorable starting time is used. Write L=log X. Uniformly along H/L²→∞ we obtain

    ⟨A⟩ ≥ ((√3−1)/6 − o(1)) H⁴/L⁴,
    ⟨Q(S,n+p)⟩ − ⟨N1⟩ ≥ ((√3−1)/6 − o(1)) H⁴/L⁴.

At H=X^(2/3) the lower scale exceeds H² by a factor X^(4/3)/L⁴. In particular the desired fourth moment would require −⟨N1⟩ at least this large in order. This is a necessary condition, not an independent proof of that compensation.

## Accuracy required

A sharper conditional diagnostic uses P4=⟨p⁴⟩ and r=||S||₄/P4^(1/4). For r≤1 and H/L²→∞,

    (⟨N0⟩,...,⟨N4⟩)/P4 = (1,−4,6,−4,1) + O(r + L²/H)

componentwise. Indeed ||c||₄≤(1+r)P4^(1/4). Replace c by p one factor at a time in the degree-four parts using Hölder, at total cost O(r P4). The lower terms in each displayed sector are bounded by a constant times J(p²+c²)+J², costing O(J√P4+J²) in the integral. Divide by P4 and use its lower bound. The target would imply r≪L/√H, but the sum of these five normalized entries must then be O(L⁴/H²) in absolute value by the two Q inequalities. Leading coefficients alone give far too little precision. In the other direction an upper bound of order H²/P4 on the normalized sum suffices. Replacing H²/P4 by L⁴/H² for this converse would need an upper comparison for P4 too.

This is the distinction between retaining a main term in a global inequality and bounding isolated contributions. The algebra keeps the prime and composite terms together. No Weil positivity estimate, principal-window bound, RH, GRH or independence hypothesis is imported. The HitGrid estimate and the subsequent cancellation target are open. Next test the signed cubic composite sum sampled by a single prime, keeping its moving start overlap with the remaining sectors. Estimating its magnitude alone cannot prove the needed precision.

## Audit

Lean on Nucleus checks the recurrence algebra, split, completed square, lower bounds, tangent, necessity and both scalar transfer inequalities. The induction on site lists, integration, asymptotics and Hölder comparison are hand arguments. Run python prime225.py > prime225.csv. For integral H each integer start represents a unit cell. Raw columns sum over starts. Divide by unit=XH² for normalized values. Direct enumeration checks every sector on the smallest band. All bands check the exact split and inequalities. Shuffling permutes supported composite signs only, preserving the prime sites and the total composite sum, while disrupting the multiplicative law.

At X=1000000,H=10000 the actual normalized N1 is about −7304.61 and Q is about 0.0131. The normalized S4 is about 0.2610 versus 0.1215 for the shuffled control. This single control also exhibits strong compensation. Neither its ordering nor the observed small residual establishes a uniform gain from actual arithmetic.

## Unconditional leading compensation in the upper range

We can actually discharge the small-r condition in a range. Use the published mathematical input of Matomäki, Radziwiłł, Shao, Tao and Teräväinen, [Higher uniformity of arithmetic functions in short intervals II, Theorem 1.1(i), equation (1.4), p. 3](https://arxiv.org/pdf/2411.05770#page=3). This is an external analytic theorem, not part of the Lean replay. Fix 0<ε<1/3. Take X^(1/3+ε)≤H≤X^(2/3), using a smaller ε in the cited result. For each width the exceptional set may depend on H.

Use a fixed circle with a fixed Lipschitz character (constant complexity), and a linear orbit giving exp(π i s x), i.e. ordinary additive frequency s/2. The supremum over polynomial sequences allows all real turns at once. The starred maximum includes each of the two progressions 1 and 5 modulo 6 clipped to the padded band. On starts in [X,√3 X] the total magnitude outside an exceptional set of measure O_A(X/L^A) is therefore O_A(H/L^A). The omitted starts below X have length H. Both bad sets cost at most J per sum, including boundaries. Consequently

    ⟨sup_s |Σ f(x)exp(π i s x)|⁴⟩ ≪_A H⁴(L^(−4A)+L^(−A)+H/X).

Here x runs in the padded moving window and f is the restricted Möbius signal. Since H/X≤X^(−1/3), this saves arbitrary fixed powers of log X. In particular r ≪_K L^(−K) for every fixed K, taking A>4(K+1) and using the global P4 lower bound. Thus in this range the five integrated sectors divided by P4 are unconditionally

    (1,−4,6,−4,1) + O_{ε,K}(L^(−K)),

and ⟨A⟩/P4 tends to 3 while ⟨N1⟩/P4 tends to −4. Here A in angle brackets means the marked sum, distinct from the adjustable theorem exponent. The ratios concern s=0. The same theorem controls the full pen at every turn, without a comparable lower bound for the prime pen away from zero. No endpoint matching was used.

This transfer gives genuine relative cancellation, even after excluding repeated sites. It does not give the needed absolute scale. The fourth moment budget is H², whereas H⁴/L^K is larger for every fixed K here. An arbitrary fixed logarithmic exponent cannot be chosen to grow with X. Nor does this argument cover the shorter widths. The next test is to exploit the signed prime-triple overlap for the difference beyond these leading terms, including exceptional starts.
