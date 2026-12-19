# Explicit positivity thresholds at fixed García height 92,149

[Transfer lemmas](ExplicitCutoff.lean) · [Factor and π bounds](CutoffFactors.lean) · [Thresholds at margin 1/149](Cutoff149.lean) · [Combined replay](cutoff.log) · [Factor replay](factors.log) · [Integer checker](check_cutoff.py) · [Numerical output](results.txt)

For a valid crossing ledger at height 92,149 with the signed exception and internal matching conditions from Height, these are sufficient cutoffs for a strictly positive crossing net. Every row assumes the coefficient enclosure below. For the last two rows the weighted sum is a further hypothesis. Only the last row needs a stronger sieve.

| Theorem | Sieve constant | K | Sufficient N, inclusive | Additional hypotheses |
|---|---:|---:|---:|---|
| conservative149 | 12 | 1,376,909,524,992 | 42,090,428,328,144,044,306,794,022,056 | None |
| published_weighted149 | 12 | 2,610,406,398 | 151,282,532,913,931,943,104,396 | Weighted row bound |
| stronger_weighted149 | 1/3 | 72,511,289 | 116,730,350,007,234,208,913 | Weighted row bound and stronger sieve |

These thresholds concern **fixed height**. They do not locate the first positive band, prove a reversal along the moving cube-root cutoff, or establish the independent cancellation bound.

## How the proof works

Write C for the coefficient at this height. The supplied enclosure bounds (π²/6)C above by −288989263793060087905784590731679120390206058112 / 10⁴⁸. Using π² < 10, Lean deduces C < −1/6 − 1/149. A number with at least eleven distinct prime divisors is at least 200560490130, the product of the first eleven primes. This bounds the factor weight on all relevant moduli by 1024.

For a counting error at most K√N, the inequality N ≥ (DK)² + 8D forces K√N + 4 < N/D. The error and the cost of internal exceptions then fit the coefficient margin. The original adapters using D = 150 also passed replay. The table uses D = 149.

The weighted routes assume weightedRows 92149 ≤ 54383466611638624 / 1000000000. Lean proves how sufficient integer inequalities imply this bound. The integer sum and the coefficient enclosure were evaluated with Python. Their values enter Lean as premises. The theorem combining truncation and tail estimates does not itself supply either estimate needed for SixSieve (1/3).

## Verification

All 21 named theorems passed compilation, leanchecker and the axiom audit using Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. This was an isolated target replay using existing compiled dependencies including Height. The original adapter required syntax, coercion, addition-order and warning repairs. No additional mathematical assumptions were introduced to repair those statements.

Run python check_cutoff.py with standard Python to regenerate results.txt. For Lean, use the parent García project replay.py on Linux with the pinned Lean and Mathlib dependencies. It builds the prerequisites and these three modules in order. The source and receipt checks are also available through python verify.py in this directory.
