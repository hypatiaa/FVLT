# Can the higher conductors offset the total square?

**Open.** The higher contribution has both signs on the balanced clock. A large common prime gives a smaller copy of the form with an inherited mask. The coefficients of those copies contract. The remaining signed sum needs an independent estimate.

## What the clock measures

Use the [balanced assignment](GainBand.md) at the largest power of two H at most √n. Write M for the sum of the surviving signs. For the kernel 1 plus the strip indicator the constant contribution is 4M²/3, including M²/3 from the strip. The nonconstant periods 3,6,...,3H contribute L with |L| ≤ 18n under the balanced construction. Write T for the higher periods. These periods are orders of characters, rather than a cutoff in frequency index.

| refreshed n | 4M²/3 | L | T | W |
|---:|---:|---:|---:|---:|
| 900 | 484/3 | −115/768 | 23761/256 | 254 |
| 200000 | 8748 | −721/8192 | −100654383/8192 | −3539 |

At 900 the 91 active signs sum to −11. For each ordered pair take the sum t of its assigned ticks and the distance k of t to 48ℤ. On 12288 ticks the exact higher kernel is

    1[|t| < 2048] − (86 − 1[k < 16] − ½ 1[k = 16])/256.

Indeed the 256 lifts of a residue meet the central interval in 85 or 86 places, with half weight at a boundary. Summing the signed kernel directly gives 23761/256. The included script checks all 8281 pairs against the product strip and this total. Other rows recover T from the exact low projection and a separate arithmetic evaluation of W. The individual spectral pieces depend on the assignment. A fixed sign of T is unnecessary when M² is already small. Bounding 4M²/3 + T alone merely restates the target up to the controlled band.

## A smaller-scale decomposition

At real scale x ≥ 1 take squarefree sites coprime to six in (x,√3 x]. Use μ or the inherited surviving signs u. Let K be 1 plus the indicator of 3x² < 2ab ≤ 4x². Sum u(a)u(b)K over ordered pairs including the diagonal.

Label a site by a prime p ≥ 5 dividing it with √(2x) < p ≤ x, if present. Two different such primes would have product above 2x, impossible. The p-sites are precisely p times the sites at x/p. Every cofactor is below p since √3 x < p². Thus μ(pc) = −μ(c). Put u_p(c) = −u(pc). Both signs reverse and K rescales exactly.

Let R be the signed sum on pairs with no common selected label, including pairs of unlabelled sites. Then

    W(x,u) = R(x,u) + Σ_p W(x/p,u_p).

R retains the constant-kernel term M² − Σ_p M_p² as well as the restricted strip. Equivalently sum each row against the full signed prefix differences and total after excluding its own labelled block, excluding nothing for an unlabelled row. This prescription uses no estimate on W. Each ordered entry stops once, at its first separation or the terminal node. Children are disjoint in sites. A site still occurs in multiple quadratic entries. No matching credit is taken for those occurrences and no endpoint-disjoint matching theorem is claimed.

At 900 the refreshed children total 59 and R = 195. A fresh sweep in each child gives 268, changing 51 site decisions. Its correction is −209. At 200000 the correction is −49086. Use inherited masks at every depth to avoid silently dropping this term. For 900 the successive outside sums are 195, 59, 0.

## Why the weights contract

The following elementary argument is on paper. Write θ(t) = Σ log p over primes up to t. The primes in (m,2m] divide the central binomial coefficient, at most 4^m. Summing at powers of two and rounding up gives θ(t) = O(t). In log(⌊t⌋!) the prime powers of exponent at least two contribute at most t Σ_{j≥2} log(j)/(j(j−1)) = O(t). Replacing each first-power floor by t/p costs at most θ(t). Comparing the factorial with the integral of log gives

    A(t) = Σ_{p≤t} log(p)/p = log t + O(1).

Split the selected primes at x^(3/4). Each interval has logarithmically weighted sum at most (log x)/4 + O(1). Divide by (log x)/2 and 3(log x)/4 respectively. Thus Σ 1/p ≤ 5/6 + O(1/log x), eventually at most 9/10. The Lean weight lemma uses the sufficient upper bound 0.26 log x for each interval.

Stop below that threshold. Use height ⌊x⌋, normalized form W/x, remainder R/x and weights 1/p. At terminal nodes use R = W, bounded after normalization by the trivial 2|V|²/x on a bounded interval. An independent |R| ≤ Bx on every reachable nonterminal population would imply |W| ≤ Cx by descent with C at least 10B and large enough for terminal cases. The missing step is uniform control of the signed cross-block and unlabelled rows, including bias from inherited survival. Contraction alone supplies no such estimate.

## Checks

[Lean](PrimeDescent.lean) checks rescaling, the size obstruction, sign and defect algebra, the conditional weight estimate, normalized induction and band transfer. The prime estimate and arithmetic identification above are hand arguments. The [table](descent67.csv) is finite evidence. Run python descent67_check.py beside grid_check.py and gainband.csv to regenerate it. Each row aggregates a depth, counts candidate sites before masking and rounds each reciprocal upward to a billionth for the weight check. No principal window, RH, GRH or assumed original bound enters the reduction.
