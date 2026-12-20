# When the unfiltered core crosses zero

## Local mechanism

Let C(n) be Sweep.core 1 n, the sum of w(a)(2/n−1/a) over n/2 < a < n. Here w is the Möbius weight times the product of q/(q+1) over prime factors, zero on multiples of 2 or 3. Write A(n) for the sum of w(a) over the same interval.

    n(n+1)(C(n+1)−C(n)) = (n−1)w(n) − 2 A(n) = I(n).

All old terms drift together. A term reaching the lower boundary contributes zero. The incoming weight supplies the first summand. The strict crossing test is exactly

    C(n) I(n) < −n(n+1) C(n)^2.

Zeros at either endpoint are excluded. Both formulas are proved for every positive integer n in Crossings.lean.

## What signs can buy

For slots n ≤ X, take positive anchor b and witness m with C(b)C(m) ≤ 0 and |b−m|√n ≤ D max(b,m), D ≥ 0. Then |C(b)| ≤ 3D/√n. The Lean theorem funded bounds the absolute value of the sum of these readings with any weights of magnitude at most one by 6D√X. In the frozen experiment b ≥ n/2, so an opposite sign within √n gives D=2. This is a sufficient test on the covered slots. No proof that a fixed D covers the full population follows.

## Exact accumulated mass

For E(n)=n C(n)^2, H(n)=4(A(n)+w(n))C(n)/(n+1), and L(n)=C(n+1)^2+n(C(n+1)−C(n))^2 ≥ 0, Lean proves for any real selector u and 1 ≤ a ≤ b

    2 ∑ u(n)w(n)C(n) = u(b)E(b)−u(a)E(a)
      + ∑ [u(n)(H(n)−L(n)) + (u(n)−u(n+1)) E(n+1)].

Both sums use a ≤ n < b. A constant selector removes the last contribution. A sparse selector can restore the whole difficulty. At X=2^24 on the selected raw population twice the mass is 1.094249. The selector-change term is 1.106065, H contributes 0.000426, L costs 0.012243, and the endpoints vanish. This is an accounting identity, not an independent cancellation proof.

## Masked check

Run python masked.py with NumPy. Nine consecutive dyadic bands test all transitions 32768 ≤ n < 16777216. Each batch computes the next reading from C(n), the entering weight and old sum before revealing C(n+1) from direct prefix differences. These share arithmetic data. This JEPA-inspired mask uses no learned model. The four hits and false-positive counts in results.json are ordered as full prediction, entrance alone, drift alone and drift with incoming increments cyclically shifted one slot in each batch. The last control also moves incoming values onto forbidden residues. The five terms in all_terms and selected_terms are raw signed mass, H, L, selector change and endpoint difference.

Floating-point tests found 11,769 strict crossings. Full prediction matched all. Entrance alone matched 11,768 with zero false positives. Drift alone caught exactly the remaining crossing. The shifted control caught none. Reproduce that exceptional event with python witness.py. At n=486386 the even index forces w(n)=0. Integer floor enclosures with denominator 2^80 give C(n)<0<C(n+1), see witness.json. Each of fewer than n summands is rounded down with lost numerator less than one. This certifies the example computationally. No claim of uniqueness beyond this search is intended.

For the frozen test retain squarefree X/2 < n ≤ X with all prime factors above 19 and largest factor squared at most n. Set t=floor(√n), b=t² or t²+t, whichever is latest at or before n. Search integer readings around b for an opposite sign within √n. At X=2^24 only 19,044 of 156,919 selected slots qualify. Their absolute mass before grouping by anchor is 0.031370 out of 2.572031 (1.22%). The signed contribution is −0.003649 of +0.552551. The denominator here counts absolute individual terms, unlike the earlier sum of absolute grouped weights. The exact energy identity above uses raw C(n) in place of frozen C(b).

## Verification

Crossings.lean imports Cores in the FVLT divisor-layer project. Nucleus ran Lean 4.35.0 with warnings as errors, leanchecker and axiom checks for nine declarations, recorded in crossings.log. No principal-window estimate enters. Numerical selection, crossing counts, and interval arithmetic are outside Lean. The open work is to control mass far from the crossings, especially the selector contribution.
