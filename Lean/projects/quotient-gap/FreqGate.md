# A wider direct estimate for the three short-interval scales

[Lean](FreqGate.lean) · [Nucleus replay](FreqGate.log) · [Exact comparisons](freq100.csv) · [Script](freq100_check.py)

This is a conditional reduction of the frequency estimate in [Matomäki et al., Lemma 3.5, equations (3.9) and (3.10)](https://arxiv.org/pdf/2411.05770v2#page=31). Write H for the paper's short length H₁ (the project's h), W = R³⁰ for its saving parameter, and y = T/X. W here is unrelated to the signed mass W(g).

## Keep the factor TH/X

Let E be the integral of |AB|² over a measurable subset of |t| ≤ T. Suppose R ≥ 1, H ≥ R⁹, yH ≥ 1 and C ≥ 0. Assume the product mean-value bound E ≤ C(1+y). When yH < R⁹ also assume the integral of |B|² is at most C(1+yM) and |A| ≤ R⁻¹⁰ through |t| ≤ XW/H. This last range contains the entire low band. The clipped mod-six polynomials have the required pointwise bound under the previous dyadic input by smallFirst, for either orientation. The constant C may carry logarithmic losses.

For yH ≥ R⁹ the product bound gives R⁹ E ≤ 2CyH directly. Below this cutoff use R²⁰ E ≤ C(1+yM). Comparing to the same target requires only

    1 + yM ≤ 2yH R¹¹.

The most restrictive y is 1/H. Thus M ≤ H(2R¹¹ − 1) suffices, extending the direct calculation beyond the paper's convenient M ≤ H/R⁹ split. If R⁹(H+1) ≤ 2H, the product bound alone suffices throughout. The disjunction is exact for this pair of numerical comparisons with constant two. Failure of both comparisons does not imply that the actual integral is large. The 48 rational cases include two such failures at the first cutoff.

## Why the largest blocks fit here

Put L = log n ≥ 2 and assume √n ≥ 64L²⁴. Choose b = floor(√n/(4L⁸)) and H = floor(√n/(32L²⁴)). The lengths theorem checks the two upper budgets in [CompareArc](CompareArc.lean), positivity of H and √n ≤ 64HL²⁴. For R ≥ L³ we have R¹¹ ≥ 128L²⁴. Thus for X = n/2, n, 2n even the largest M ≤ √X is covered. The same argument holds for all 0 < X ≤ 2n. The theorem projectBand applies the integral comparison on this whole range.

Take R a sufficiently large fixed power of log n to pay for the mean-value losses, recombination and the desired log saving. R = L³ only ensures geometric coverage. The condition H ≥ R⁹ then holds eventually by power growth. For these choices the remaining large-block argument of Lemma 3.5 is unnecessary for this frequency comparison.

## Remaining obligations

The mean-value estimates for the product and companion, the external Möbius input, the passage from frequency integrals to short intervals in Lemma 3.3 and the correction term still need verification in Lean. A common C must work across the relevant blocks. No pointwise cancellation estimate follows here. [ScaleSplit](ScaleSplit.md) counts ordered pairs once, while individual factors may recur. This argument uses neither a principal-window estimate nor RH, GRH or the target bound.
