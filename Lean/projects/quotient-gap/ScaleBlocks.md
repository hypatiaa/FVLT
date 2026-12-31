# Pointwise improvement on long ranges of cutoffs

Hand proof for review, using [StripResidues](StripResidues.md) and its contour estimates. This concerns the original unshifted ordered sum W(n) of μ(a)μ(d) times 1 + 1{3n² < 2ad ≤ 4n²} for n < a,d ≤ √3 n, both coprime to six.

Write L=log n, c=1/48.0718 and define B>1 by L=B^(5/3)(log B)^(1/3)/c. Set

    x₀=(4/3)^(3/5),   f(x)=x+2x^(−2/3),   m=f(x₀)=5x₀/2,
    h=5(2/3)^(3/5)>m.

There exist absolute δ,η>0 such that for every sufficiently large real Y, some X in the block Y≤B(X)≤2Y satisfies

    |W(n)| ≤ n² exp(−(m+δ)B(n))    for EVERY integer X ≤ n ≤ X^(1+η).

The whole indicated range lies in the block. The gain over m is fixed but unevaluated. It improves the pointwise estimate on these ranges even without averaging W. The worst-case estimate over the entire block stays unchanged.

## Count once across the block

In StripResidues the possible representative zeros satisfy 1−β ≤ 50B/L and |γ| ≤ 4 exp(6B). For every B in the block they therefore lie inside

    1−β ≤ 50 c Y^(−2/3)(log Y)^(−1/3),     |γ| ≤ T*=4 exp(12Y).

The width multiplied by (log T*)^(2/3)(log log T*)^(1/3) tends to 50 c 12^(2/3). Choose a larger fixed constant. [Bellotti, Theorem 1.2](https://arxiv.org/pdf/2508.02041#page=2) and conjugation bound the number of zeros here by an absolute integer M for all large Y. The list may change between blocks. No common choice of contour within a block is necessary.

For each n, after division by n², StripResidues bounds the remainder by exp(−(h−o(1))B). For comparable retained heights use the larger |γ|. The one inverse height from the sloping edge and both zero-free losses give at most

    exp(−(f(log|γ|/B)−o(1))B)

per pair, as in [ExcursionTurns](ExcursionTurns.md). Incomparable heights already meet the remainder estimate. All losses tend uniformly to zero in the exponent coefficient as Y increases. There are at most M² pairs.

## Remove narrow intervals around the minimum

Put t=log B and tγ=log(log|γ|/x₀) for |γ|>1. Only such heights contribute eventually. For v=tγ−t,

    F(v)=f(x₀ exp(v))=x₀(exp(v)+(3/2)exp(−2v/3)).
    F′(0)=0,   F″(v)=x₀(exp(v)+(2/3)exp(−2v/3)) ≥ 2x₀/3.

Use the first summand for v≥0 and the second for v≤0. Hence F(v)≥m+x₀v²/3. Remove the open intervals |t−tγ|<r. Their total length in t is at most 2Mr. Outside them, for fixed r>0 and sufficiently large Y, the pointwise improvement holds with

    δ = min(x₀r²/6, (h−m)/2).

The spare exponent absorbs the uniform errors and bounded number of terms. This measures exceptions in log B, with no natural-density assertion for integers.

Take r=log(2)/(4(M+1)). At least half the t-block remains in at most M+1 components. One closed component has length at least ℓ=log(2)/(2(M+1)). Inverting B at its left end gives X. Across length ℓ the ratio of log cutoffs is at least exp(5ℓ/3) by the defining equation. Take η=exp(5ℓ/3)−1.

## What remains

An elementary comparison over H≤n/2 steps costs O(nH) since each step changes O(n) pairs, including only boundedly many product crossings per row. At H of order n exp(−0.434633 B) that budget exceeds the previous pointwise estimate. Thus the sign reversals alone do not give this improvement. The gain here comes from restricting how often a zero can be near the minimizing height. It leaves the exceptional intervals uncontrolled beyond the previous bound. No endpoint is allocated to a matching, no extra capacity is inferred from repeated cutoffs, and no original cancellation estimate, principal window, RH or GRH is assumed. Even the improved bound is much larger than n.
