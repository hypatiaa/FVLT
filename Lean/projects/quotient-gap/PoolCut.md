# Pooling exact common divisors

[DiagStrip](DiagStrip.md) · [TwinMean](TwinMean.md) · [SignedCut](SignedCut.md) · [Lean](PoolCut.lean) · [Replay](PoolCut.log) · [Audit](pool237.py) · [Data](pool237.csv)

**Hand proof using Ramachandra (11).** For sufficiently large X, take X^0.665/4 ≤ L ≤ 2 X^(2/3), lengths 0≤l,u≤L and a cut with X≤b−l≤b≤b+u≤floor(√3 X). Let f(n)=μ(n)1_{(n,6)=1}. For integer x,y put

    U(T) = Σ_{b−l<x≤b<y≤b+u, (y−x)/gcd(x,y)≤T} f(x) f(y).

Uniformly for real X^0.071 ≤ P ≤ L²/X, λ=(log X)^(1/6),

    sup_{0≤T≤P} |U(T)| ≪ LP exp(−0.42 λ).

When L=X^(2/3) this reaches P=X^(1/3), versus X^0.080 in TwinMean. The earlier coefficient 0.85 is stronger on the overlap. This is a range extension with subpower decay relative to LP. It is not a power saving or a linear estimate. For P up to L the proof gives the same right side multiplied by 1+XP/L².

## Physical decomposition

Bypass the density approximation and the spectral truncation. For each physical pair set m=gcd(x,y), r=x/m, s=y/m. Then (r,s)=1 and the signed weight is

    f(m)² μ(r) μ(s) 1_{(rs,6m)=1}.

Indeed repeated primes kill a term and the fresh prime reversals in m occur twice. The original pen phase exp(π i v m(s−r)) is evaluated at v=0 here. DiagStrip controls simultaneous movement of the cofactor coordinates after density replacement in its smaller range. Here the same invariant s−r restricts both coordinates about b/m. No transfer of a nonzero physical phase is assumed.

Set E=exp(0.42 λ), M₀=L/P. Omit m outside [M₀/E,M₀E]. Each m has at most O(min(P,L/m)²) candidate pairs. Indeed r,s are within P of b/m on opposite sides, and for m≤2L each half has at most L/m+1 sites. For m>2L no positive lag fits. Thus both tails together cost O(LP/E), even when M₀/E<1. Keep central m with f(m)²=1. Work in dyadic blocks M≤m<2M with M≥1, clipped to the central range. Write R=X/M. Then

    R ≪ XPE/L,    MP ≤ LE,    R ≫ XP/(LE).

Use the exact crossing indicator on (r,s) with s−r≤T. Each row and column is an interval of at most P sites, including the clipped edges. Expand the coprimality indicator by Σ_{q|r,s} μ(q). Only q≤P contribute. With Q=floor(X^0.0005), the cost for q>Q is O(P²/Q) per m, since each half in the P neighborhood contains O(P/q) multiples. Total O(LPE/Q). These are signed inclusion-exclusion terms with no new endpoint capacity.

## Average before removing the arithmetic masks

For squarefree q≤Q coprime to 6m put

    f_{m,q}(n)=1_{q|n}1_{(n,6m)=1} μ(n).

Other q in the expansion contribute zero. Use the forward mean B_{m,q} of this function over shifts 1 through H=floor(P/E³). Replace both factors independently. For fixed shifts change variables and telescope the two kernel changes. Each affected line has at most 2H changes in absolute mass because it is an interval. The other coordinate takes O(P/q) possible multiples even in the enlarged range. Hence the cost is O(HP/q) per m,q, in total O(LP log X/E²). This pays for moving the mask with the signal, not for assuming it unchanged. Individual terms of the expanded sum are not additional physical pairs.

By 2|ab|≤a²+b² and the row and column bounds, the absolute value of each smoothed form is at most

    P Σ_{|n−b/m|≤P} |B_{m,q}(n)|².

All these n are comparable to R since P/R ≪ LE/X=o(1). For N=6mq use the convolution

    f_{m,q}(n) = μ(q) Σ_{qd|n, rad(d)|N} μ(n/(qd)).

At a forbidden prime the constant local sequence 1 convolved with μ kills every positive exponent. At any other prime only the unit term of the mask enters. This proves the formula also when a prime of q repeats.

Take d>Q first. For any fixed σ,ε>0,

    Σ_{rad(d)|N} d^(−σ) = ∏_{p|N} (1−p^(−σ))^(−1) ≪_{σ,ε} X^ε.

Indeed N≤X² eventually, and each large prime factor costs at most p^(ε/2). Using σ=1/2 gives a reciprocal tail O_ε(X^ε/√Q). Taking σ sufficiently small also gives O_ε(X^ε) admissible d up to 5X. Counting multiples over the enlarged interval of length O(P), the absolute sum of the tail at a fixed m,q is O_ε(X^ε(P/(q√Q)+1)). This holds after averaging as well. The pointwise bound is O_ε(X^ε) by divisor counting. Multiplying the bounds and summing q gives squared energy per m

    ≪_ε X^(2ε) (P log X/√Q + Q).

After multiplication by P and summing m this is O(LP X^(−0.0001)), for instance with ε=0.00001. Separate the two ranges in the square with a factor two.

## Pool the starts, including repetitions

For a=qd define the universal signal

    B_a(n) = H^(−1) Σ_{n/a<j≤(n+H)/a} μ(j).

Weighted Cauchy bounds the small-d square by (1+log Q) Σ_{d≤Q} d |B_{qd}(n)|². Only now may we drop the m-dependent condition rad(d)|6mq. For a fixed n, any two contributing m≤m' in this block satisfy

    X(m'−m)/(4M²) ≤ b/m−b/m' ≤ 2P.

The multiplicity is therefore ≤1+8M²P/X. It is essential to keep the 1. Multiplied by R the cost is

    R+8MP ≪ LE(1+XP/L²).

This is the transition. Overlapping starts cost O(LE) in the dense range. Below that sampling density the available all-starts estimate charges the entire unobserved space.

## External input and exponent margins

Use [Ramachandra, Some problems of analytic number theory](https://doi.org/10.4064/aa-31-4-313-324), [pp. 315–316, (8)–(11) and Remark 5](https://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3142.pdf#page=2), scan SHA256 f4a3ee006211ffb885cc6a716a45e04d4a747e16ae7f3507ce27f19651d42fa0. As in SignedCut take F=1/ζ with all other factors 1, B=12/5, ε=1/300 and φ'=0.17. The local contour term vanishes by regularity near 1. For integer W between 1 and Z, integrating on unit cells gives

    Σ_{Z≤k<2Z} |Σ_{k<j≤k+W} μ(j)|² ≪ Z(W² exp(−(log Z)^(1/6)) + Z^0.34)

for large integer Z. This is an external unconditional input. No RH, GRH, principal window, random signs, stopping law or original cancellation bound enters.

For n comparable to R in the pooled range use a bounded number of dyadic intervals with Z comparable to R/a. Each start floor(n/a) repeats at most a times, with at most two lengths W=floor(H/a) or one greater. Put p=log P/log X. Uniformly for a≤Q² and sufficiently large X,

    X^0.4 ≤ Z ≤ X^(p+0.336),     X^(p−0.0015) ≤ W ≤ Z.

Indeed R/a ≫ XP/(LE X^0.001), W is comparable to P/(aE³), and E=X^o(1). At p≥0.071 one has 0.17(p+0.336)<p−0.0015 with fixed slack. Since 0.857^6<0.4, after normalization the sum of |B_a(n)|² over this range is O(R exp(−0.857 λ)/a²). The factor a for repeated starts cancels the 1/a in Z. The remaining a^(−2) comes from W²/H².

Sum d/(qd)² over q,d≤Q at cost O(log X). Combining multiplicity, weighted Cauchy and O(log X) blocks gives a small-d contribution

    ≪ LP (1+XP/L²) E exp(−0.857 λ) (log X)³.

Since 2·0.42<0.857, all logarithms are absorbed. Adding the tails proves the displayed result.

**Separate conditional sharpening.** Remark 4 states an improvement of (11) with exp(−g(log Z/log log Z)^(1/3)) for some g>0. If that strengthening is used, the identical proof takes E=exp(c(log X/log log X)^(1/3)) with sufficiently small c>0, giving LP/E in the dense range. This variant depends on the stated improvement, whose underlying zero-free-region argument has not been independently replayed here. The main bound above uses only (11).

## Audit, limitations and next test

The nine Nucleus declarations verify finite crossing, spacing, transition, multiplicity, weighted Cauchy, normalizations and margins. The asymptotic argument and use of the external theorem are hand work. Run python pool237.py. All 36 cases compare direct physical pair identities to the gcd decomposition and check the convolution, multiplicity, smoothing and bilinear charges. The diagnostic central band uses E=2, H=max(1,floor(P/8)), all q≤T and the full convolution. The shuffle permutes signs at fixed supported physical sites. Divide smoothedH2 and chargeH2 by H². At X=110592, L=2304, b=190782, P=T=48, actual −1 and shuffled +39 are finite observations. P=96 probes beyond the transition. These sizes do not test the asymptotic constants.

The estimate is uniform in T with scale LP, not LT for every smaller T. At L=X^(2/3) and P=X^(1/3) it gives O(X exp(−0.42 λ)), still larger than L. A linear estimate implies this bound in the dense range, while this rate alone cannot imply a linear bound. The ranked estimate and independent cancellation remain open. Next test a mean-square estimate directly on the reciprocal starts floor(b/m), preserving the common center in both halves. It must replace the additive 1 in the all-starts cost by actual arithmetic control, or exploit interference between m blocks.
