# Inverse defects on rough parents

[RankPoint](RankPoint.md) · [GapMean](GapMean.md) · [Lean](RoughParent.lean) · [Replay](RoughParent.log) · [Experiment](rough241.py) · [CSV](rough241.csv)

**Hand theorem about controls.** For each sufficiently large integer X separately put L=log X, λ=L^(1/6), D=ceil(exp(λ/2)), h=ceil(X^(1/3)). For any fixed 0<β<1/6 take Y=floor(exp(L^β)). On the band (X,floor(√3 X)] there are walks with exactly the restricted Möbius support, preserving every fresh prime reversal for 5≤p≤Y globally, satisfying the inverse equation on all but O(X/L^β) coprime-to-six sites, yet

    p(h) h ≍ X/D.

They obey the numerical interval envelopes of RankPoint at all twelve turns. Thus even density-one compliance with the inverse together with these prime rules and envelopes cannot force the desired O(X/h) bound on p(h)h. This increases prime coverage from λ/4 to beyond any fixed power of log X. It gives no improvement to the exponent for actual μ. Full inversion uniquely determines μ by triangular recursion, so these controls are excluded by the full arithmetic.

## Exact inverse localization

Write R for the product of primes 5 through Y. For squarefree n coprime to six put g(n)=μ(d)σ(n/d), d=gcd(n,R), with σ(1)=1. Set g zero otherwise. Define E(n)=Σ_{a|n}g(a) on integers prime to six. Whenever p divides both n and R, pair each divisor a prime to p with pa. Higher p powers vanish. Thus E(n)=0 exactly, even with arbitrary parent signs. In particular E is supported on rough numbers, including 1. Conversely on this monoid g=μ*E by inversion, so for any interval I and rational turn s the signed reading is exactly

    Σ_{b rough} E(b) Σ_{a in I/b, gcd(a,6)=1} μ(a) exp(π i s b a).

This is an identity of divisor contributions. Multiple representations of a site give no extra matching capacity. Sparsity alone controls neither defect magnitudes nor their signed dilations. On rough parents correcting defects via this formula would itself use μ. No independent estimate follows from inversion alone.

## Elementary sieve details

Put P=∏_{p|R}(1−1/p). We have P≥1/√Y by telescoping as in RankPoint and P≪1/log Y since its reciprocal includes all reciprocal integers ≤Y coprime to six. For S=Σ_{p|R}1/p, taking u=1+1/log Y gives S≤e log(1+log Y) by expanding the finite Euler product at u and bounding Σ n^(−u) by the integral test. Truncate inclusion-exclusion at adjacent odd and even orders around 100 log(2+log Y). These bracket the indicator by the alternating binomial identity. In the main term the error at order k is at most S^(k+1)/(k+1)! by Bonferroni for independent finite product weights (equivalently expand the product with nonnegative remainder bounded by the next elementary symmetric sum). This is o(P), since log P≥−2S and m!≥(m/e)^m. Counting in any unit class mod 12 in an interval of length T therefore gives

    (T/12)(P+o(P)) + O(exp(O(log Y log(2+log Y)))).

Indeed each squarefree product gives one congruence class by CRT, with rounding cost one. The additive error is o(D/√Y). Taking T equal to band length proves the defect count above. Taking T=D gives ≫D/√Y candidates per full block. Larger prime squares eliminate O(X/Y+√X) positions overall, so only o(X/D) full blocks can lose all candidates.

## The moving interval improvement

Use alternate full D-blocks, marking one eligible squarefree rough site in class 1 mod 12 whenever possible. Give these ≍X/D parents alternating batches of 3h equal signs. They have no other child in the band. Alternate signs of the remaining squarefree parents separately in increasing order per unit class mod 12, starting positive. For s=j/6 the phase is constant at fixed d and parent class.

In any interval of W≥X^0.1 steps the unmarked contribution is at most

    (Y+5) M(W),    M(W)=#{d|R : d≤W}.

Indeed d≤W costs at most four per d by alternation. For d>W multiply its primes in increasing order until the first product r>W/Y. Then r≤W. Assign the site once to that r. There are at most W/r+1≤Y+1 multiples per r. This avoids paying for all divisors of R. For t=1−1/log Y,

    M(W) ≤ W^t ∏_{p|R}(1+p^(−t)) ≤ W^t exp(e S).

Thus the filler is o(W exp(−λ)) uniformly since L/log Y dominates λ and log Y. For smaller W use W. Marks contribute at most min(3h,1+W/D). Together these give O(W exp(−λ)+X^0.59) and squared reading O(X^0.34+W² exp(−λ)) pointwise, hence also in mean square. These compare only the printed error envelopes of [Ramachandra (10) and (11)](https://doi.org/10.4064/aa-31-4-313-324) as used in RankPoint. No claim about the underlying Dirichlet series.

Every completed run has W≥h, hence h≤1+W/D+o(W/D), giving the upper count. For the lower count partition at the last mark of each full batch, starting at X. At least half of the ≍X/(Dh) disjoint complete intervals have length O(Dh) by total length. Their filler is o(h), so the displacement exceeds 2h in magnitude and forces a reset regardless of the incoming residual. No step is reused.

## Verification and next question

Six Lean declarations check finite pairing, counting and reset inequalities only. The sieve, construction and asymptotics are hand proofs. Run python rough241.py for exact diagnostics with fixed D=12 and Y=11,31,97, independent of the asymptotic parameters. At X=2097152 and Y=97 the control has 134 resets against 26 actual. Of 511740 coprime sites, 184761 are rough and 103134 have nonzero E, all rough. The finite sample alone gives no density conclusion.

Next isolate the signed contribution of rough parents with two or more large prime factors against prime parents in the same stopping intervals. Full inversion fixes their signs but does not bound that sum by itself. Independent cancellation remains open.
