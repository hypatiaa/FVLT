# Signed reconstruction with constant absolute error

[Lean](SignedArc.lean) · [Nucleus replay](SignedArc.log) · [Dependency](SignedEdges.lean) · [Product arc](ProductArc.md)

For the original ordered sum W₀(n) over n < a,b ≤ √3 n coprime to six, use the actual signed weights μ(a)μ(b)(1+1{3n² < 2ab ≤ 4n²}). Let W_k use the same weights multiplied by z^k, where

    u = ab/n²,    z = exp(i (log u/(4 log 3) − 1/8)).

Form the single signed combination

    S_m = Σ_{j=m}^{2m} Σ_{k=0}^{2m−j} (−1)^k binom(2m,j) binom(2m−j,k) W_{j+k}.

The Lean definitions original and signed divide both sums by n². For n≥1 the unnormalized statement of actual is

    |W₀(n) − S_m(n)| ≤ 2n² 2^(−m).

With m=ceil(2 log n / log 2), constantCost bounds that error by **2** for every positive integer n. Thus at this depth either sum has a uniform linear bound if the other does. The same holds for any fixed growth exponent between zero and two. No matching is used. All coefficients for each ordered pair are combined before applying a norm. There is no separate budget for each appearance of an endpoint.

## What Lean checks

* inArc and budget verify the product range and total absolute weight for the actual finite population. The upper cutoff uses x² ≤ 3n² with a redundant x ≤ 2n enumeration limit.
* chord, arc, tail and transfer bound the omitted binomial terms on the product arc.
* expandTerm and together prove that the signed rotation sum is exactly the polynomial applied inside the ordered sum.
* actual and constantCost give the errors above, without spectral or cancellation hypotheses.
* logTail, necessary and actualNecessary address the earlier depth ceil(log n) in [SignedEdges](SignedEdges.md). They remove the supplied reconstruction error. The zero-free implication still assumes spectralInput and an eventual power saving for the signed combination with the stated exponent cap.

This verifies a transfer, not a power saving. The large integer coefficients can also make direct floating-point evaluation unreliable. No claim about numerical stability or the missing analytic contour proof is made.
