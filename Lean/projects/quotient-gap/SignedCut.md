# A saving on the signed reduced-distance sum

[CommonCut](CommonCut.md) · [CutRatio](CutRatio.md) · [PrimeWalk](PrimeWalk.md) · [Lean](SignedCut.lean) · [Nucleus replay](SignedCut.log) · [Audit code](signed233.py) · [Data](signed233.csv)

**Hand proof using Ramachandra (11).** We obtain a uniform saving on the signed sum itself for all supported pairs up to a specified power cutoff, including ordinary composite entries. The earlier power saving was on a replacement error. This result uses a larger cutoff to put the cofactor intervals in the range of the external theorem. It does not give a power saving on the signed sum or a linear hit bound.

## Claim

For large X take X^0.665/4 ≤ L ≤ 2 X^(2/3), P=floor(X^(3/40)), λ=(log X)^(1/6). On (X,floor(√3 X)] let f be μ on sites coprime to six and zero otherwise. Let b be a cut in the band with left and right lengths l,u in [0,L] clipped to the band. For every real 0≤T≤P let

    U(T) = Σ f(x)f(y),  b−l<x≤b<y≤b+u,  (y−x)/gcd(x,y)≤T.

Uniformly,

    sup_{0≤T≤P} |U(T)| ≪ L P exp(−λ/200).

The reference scale is LP even when T is small. The elementary absolute count from CutRatio is O(LT). The gain over LP exceeds every fixed power of log X asymptotically. No principal window, original bound, RH, GRH, stopping law or random signs enter. We count each pair once. The correlation does not increase physical matching capacity.

## Rebalancing the common-divisor estimate

In CommonCut write x=mr, y=m(r+t), with m=gcd(x,y), hence (r,t)=1. Use the same clipped interval J(r,t) and

    w(n) = 1_{(n,6)=1} μ(n) ∏_{p|n} p/(p+1).

Now take R*=2 ceil(X^0.489) and square divisor cutoff D=floor(X^0.086). Then

    U(T) = (1/(2ζ(2))) Σ_{r≤R*} w(r) Σ_{1≤t≤T} w(r+t) 1_{(r,t)=1} |J(r,t)|
           + O(X^0.661).

Here and below |J| means real length. For clarity, r>R* forces m<X^0.511, and each m,t permits at most t crossing pairs, costing O(X^0.511 P²). For r≤R* expand μ²(m) by square divisors. The d≤D terms cost O(R* P D X^0.005) in rounding by inclusion-exclusion on 6r(r+t), using the elementary divisor bound as in CommonCut. For each d>D and t the number of possible multiples of d² for m is at most 2L/(td²). Multiplying by t and summing gives O(LP/D). Completing the density series has the same cost since Σ_r |J(r,t)| ≪ L by r>Xt/(2L) on nonempty intervals and |J|≤2Xt/r². These exponents are at most 0.661, 0.655 and 2/3+0.075−0.086 respectively. The density factor includes both 2 and 3. This argument works at pen parameter zero, not for a twisted count of m.

We can discard r>X^0.415 from the main term in absolute value at cost O(X P²/X^0.415)=O(X^0.735), below LP by a fixed power. Remaining nonempty rows have r> X/(2L). Use O(log X) dyadic blocks R≤r<2R with X^0.32≤R≤X^0.415 for large X, truncating at either end as needed.

## The row estimate

Put E=exp(λ/100). On each such block we prove

    Σ_{R≤r<2R} max_{0≤v≤P} |Σ_{1≤t≤v} w(r+t) 1_{(r,t)=1}| ≪ RP/E.    (A)

All maxima are over actual prefixes. Since (r,t)=(r,r+t), the inner signal at n=r+t equals (μ * g_r)(n) in Dirichlet convolution, with multiplicative g_r(1)=1 and for j≥1

    g_r(p^j) = 1 if p|6r, and 1/(p+1) otherwise.

Indeed the first difference of the prime-power coefficients at j=1 is zero or −p/(p+1), and later differences vanish. This keeps the full inverse identity including nonsquarefree zeros.

### Large divisors in the convolution

For d>E² bound all t≤P absolutely. With a=rad(d), we have

    g_r(d) ≤ gcd(a,6r)/a ≤ (1/a) Σ_{q|a, q|6r} q.

If d divides r+t then q/gcd(q,6) divides t. Thus at most 6P/q shifts occur for that q. At each shift there are at most R/d+1 ≤ 4R/d choices of r, since d≤2R+P≤3R. The q factor has been paid without any equidistribution assumption. Total cost is at most

    24 RP Σ_{d>E²} 2^ω(d)/(d rad(d)) ≪ RP/E.

Indeed Σ_d 2^ω(d)/(√d rad(d)) converges by the local excess 2/(p(√p−1))=O(p^(−3/2)). In particular the bound works with the r-dependent coprimality mask.

### Small divisors and the analytic input

Source checked directly in [Ramachandra, Some problems of analytic number theory, pp. 315–316](https://doi.org/10.4064/aa-31-4-313-324), [scan (8)–(11), Remark 5](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2), SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0. Take F(s)=1/ζ(s), all remaining factors 1, B=12/5 and ε=1/300, giving φ'=0.17. The contour term vanishes by regularity near 1. For integers 1≤W≤Z, by integration on disjoint unit cells the external mean-square theorem yields

    Σ_{Z≤j<2Z} |Σ_{j<n≤j+W} μ(n)|² ≪ Z ( W² exp(−(log Z)^(1/6)) + Z^0.34 ).

Take H=floor(P/E^4). Partition the t axis into consecutive H blocks. A prefix uses complete blocks plus one remainder bounded by H on the original signal. Use the triangle inequality over all complete blocks, then expand each. The large-divisor cost above applies once because these blocks are disjoint. For a fixed block (a,a+H] and d≤E² the μ interval starts at floor((r+a)/d) and has length floor(H/d) or one greater. Treat the two lengths separately. Every start repeats at most d times and lies in a bounded number of dyadic ranges Z comparable to R/d.

For sufficiently large X these Z are between X^0.31 and X^0.416. The lengths are ≥X^0.074, less than Z, and exceed Z^0.17 by a fixed power. Hence the displayed square sum is ≪ Z W² E^(−20) since 0.31^(1/6)>0.20. Cauchy gives an absolute sum ≪ Z W E^(−10). Allowing the multiplicity d and using 0≤g_r(d)≤1 gives O(RH E^(−10)/d) per block and divisor. Summing over blocks and d costs O(RP E^(−10)(1+log E)), and RH≪RP/E. This proves (A). No uniformity in varying Dirichlet series is required.

## Restoring the signed tent

As a function of t the clipped length is the positive part of

    min(l/r, bt/(r(r+t))) − max(0,(bt−ur)/(r(r+t))).

Both terms are nondecreasing and the second can be capped at l/r without changing the positive part. Total variation is at most 2L/r and the final value is at most L/r. Abel summation therefore costs at most 3L/R times the maximal prefix in (A) on each row, even at the last clipped cut. Multiplying by |w(r)|≤1 and summing gives O(LP/E) per dyadic block. Summing the blocks and absorbing log X gives the asserted bound. All constants are asymptotic.

## What is still needed

For T=P this controls signed interference among all reduced pairs in the sector. Removing it from the reversal measurement using CutRatio.stable costs at most O(√(LP) exp(−λ/400)) per cell. The factor √P still outruns that exponential saving. At L comparable to h² we need the O(√L) scale for this route. No linear ranked budget follows. At the previous smaller cutoff X^0.05 the upper envelope stated here can be worse than the elementary count. Conversely an O(L) estimate would imply the displayed result, but a bound with factor P exp(−λ/200) cannot by order comparison yield O(L). The coarse first moment and full cancellation remain open.

## Checks

Run python signed233.py with Python 3. The exact rational audit checks 66288 convolution entries across five bands, including every integer shift through 12 for every r≤R* (entries counted by band). It verifies the clipped variation and repeats the direct and reduced integer counts with the tail included at three cuts and three cutoffs per band. CSV units and outward rounding follow CommonCut. The shuffled control retains the same support. At X=2097152 the first cut gives U(2)=−77 versus +7 shuffled. Larger diagnostic T values in the table can exceed P. These are identity checks only, with no finite validation of asymptotic constants.

Nucleus Lean checks local coefficients, the shared shift divisibility, counting and tail inequalities, variation and weighted block bounds, Cauchy, multiplicity algebra, exponents and the scale comparison. The number-theoretic specialization, infinite product, (A), dyadic assembly and uniform conclusion are hand arguments using the cited external theorem. Next test whether a second signed averaging estimate across cofactor starts can lower the cost beyond taking absolute values in (A).
