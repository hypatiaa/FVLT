# The cost of restoring a prime contrast

[Lean](LogContrast.lean) · [Nucleus replay](LogContrast.log) · [Example](bias141.py) · [Parent estimates](GrowthPen.md) · [Two blocks](LiftCost.md)

Use **all** squarefree sites coprime to six in A=(n,1.1n], B=(1.5n,1.6n], unlike the equal-cardinality example in LiftCost. Let X,Y sum their respective Möbius signs. The correction (X−Y)²/2 makes the restricted form positive. It controls one side only. No matching or new endpoint capacity is asserted.

## Where the parent main term went (hand proof)

Write L=log n. For each squarefree parent d coprime to six sum log p/log(dp) for children dp in A and subtract the same sum in B, excluding p dividing 6d. Call this unsigned-parent contrast D_d. Then X−Y=−Σ μ(d)D_d. Fractional shares sum to one at each site. Define E_d by using log p/L instead, corresponding to site weight log a/L.

Use the unconditional theta estimate and partial summation in [GrowthPen](GrowthPen.md) on each interval. For d≤√n and every fixed H,

    D_d = I/d + O_H(n/(d L^H)),     E_d = O_H(n/(d L^H)),
    I = n ∫₁^1.1 [1/(L+log t) − 1/(L+log(t+1/2))] dt.

Indeed the E main terms are the same width divided by dL. The prime error for each endpoint follows by dividing the theta error at that endpoint by L. Prime exclusions cost at most log(6d)/L. In the D difference the numerator after combining fractions is log(1+1/(2t)). Thus I is asymptotic to c n/L² with c the integral of this positive numerator on [1,1.1]. The lower-order bias survives equal widths.

For larger d each contrast is O(n/d) by counting children, so the sum of their squares costs O(n^(3/2)). Squaring the uniform estimates and extending the convergent parent series gives for every fixed H

    Σ D_d² = (10.8/π²) I² + O_H(n²/L^H),
    Σ E_d² = O_H(n²/L^H).

The first sum is superlinear. The second bound is still weaker than linear. Neither is the square of the signed total. As in the [candidate Weil comparison](WeilMasks.md), cancelling the continuous main term leaves a quantitative error problem.

## Restoring the original observable

For n divisible by ten, pair positions a=n+i, b=a+n/2, 1≤i≤n/10. Set excluded values to zero. Let x,y be the two log-weighted signed values. Put p=L/log a and q=L/log b. Then

    X−Y = Σ p(x−y) + Σ (p−q)y.

Each index occurs in one aligned pair. The second term is algebraic compensation for changing weights, not a second budget. Both p and p−q decrease, since 1/(t log²t) decreases for t>1. Extend the last weight constantly by one step. Applying LogContrast.budget separately gives

    |X−Y| ≤ max |prefix(x−y)| + log(1.5)/L · max |prefix(y)|.

This follows from p≤1 and p−q≤log(1.5)/L. Thus a square-root estimate for the aligned prefix plus a square-root times log estimate for the upper prefix would suffice for this correction. Neither estimate is supplied. The second term cannot simply be dropped. The identity does not allocate endpoints across other rectangles.

## Worked checks

    n       X    Y   aligned      restore    ΣD²        ΣE²
    900     1    3   −2.18516     0.18516    5.2087     4.7239
    2000   −1    8   −9.40810     0.40810   17.9517    16.1868
    10000   8  −21   29.89878    −0.89878   84.9738   119.7873
    100000 38  −20   58.68938    −0.68938 1358.6124   527.0897

Logarithms are floating point. The unweighted signed contrast on original site indices at n=900 gives exact sums of squared magnitudes over primitive frequencies at 3,6,12,24,48,96 of 26,26,148,104,656,2176. The script uses integer residue Parseval and divisor subtraction. The first two agree because negation bijects primitive third and sixth roots and all sites are odd. Even the complex squares agree for each paired frequency. This is a repeated measurement, not two independent cancellations. These physical-index samples differ from the ranked strip clock. Nothing here bounds the common signed response uniformly.

Lean checks the algebra, growth replacement, density difference, equal main widths, finite prefix budget and odd-site identities. The analytic estimates and application to these specific weights are hand deductions. No principal window, original bound, RH or GRH is used.
