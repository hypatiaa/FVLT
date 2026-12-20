# Reconstructing a missing corner without a dominant prime

The sweep obstruction is real for the old swaps. The same atoms admit a different operation on García wires, using several restrictions on the same row. This does not pair distinct orders.

## Exact identity

Write W(n,d) for the wire at height n with inner index a required to be coprime to d, retaining the usual band and coprimality to 6. Put g(q)=q/(q+1)². For q prime coprime to 6, p and d, p>0, any_direction proves

    W(pq,d) − W(pq,dq) = g(q) W(p,dq).

The old dominant-prime argument could drop q from the smaller mask because every inner index was smaller than q. In general a multiple of q in the lower row would lift to a multiple of q². Its Möbius weight vanishes, so we keep q in the lower mask. When d=p, using the old simpler formula outside its original domain costs at most 1/q² (old_defect).

Let Q be a list of distinct primes each coprime to 6, p and d, and let R be their product. admissible_list supplies the recursive validity hypotheses. Form the alternating sum of W(pR,d times product of S) over subsets S of Q with sign (−1)^|S|. all_directions gives the result exactly as

    product of g(q) over Q, multiplied by W(p,dR).

The forecast for the fully restricted corner uses only proper subsets, with signs (−1)^(|Q|−|S|+1). The error in absolute value is at most 1/R. If p=1 the prediction is exact because W(1,dR)=0. This requires up to 2^|Q|−1 visible readings. These readings share the arithmetic data of the target.

## A uniform error estimate

For each selected height n in (a,b], take n=pR with R≥p. The product may cross √n even when every prime individually falls short. The step, band and signed_transfer theorems prove

    sum of absolute forecast errors ≤ 2(√b − √a).

The difference between the true and predicted sums satisfies the same bound for any common multipliers of magnitude at most one. In Lean the height index is i=n−1. Choosing d=p reconstructs W(n,n). The theorem controls the error only. The predicted sum still contains the full cost of the visible faces. No bound on that sum or on independent Möbius cancellation follows here.

## Examples and numerical check

At 20677=23×29×31 take p=d=23 and Q=[31,29]. Predict W(20677,20677) from W(20677,713)+W(20677,667)−W(20677,23). The forecast is 0.00182201005419. The missing contribution g(31)g(29)W(23,20677) is about 0.00006403183531. The corrected value agrees with direct summation at 0.00188604188950. At 31367009=23×29×31×37×41 even the two largest primes fall short. The Lean example verifies the three-direction choice [41,37,31].

From [proof/multi](proof/multi), run python masked.py with NumPy. In seven disjoint bands ending at powers of two from 65536 through 4194304 the test covers 58713 squarefree integers with every prime factor above 19 and no dominant prime. Select the shortest descending prime prefix with product at least the complementary factor. Two directions suffice throughout this particular sample. The deterministic JEPA-inspired test hides the final wire while exposing other restrictions of the same row. The program uses arithmetic prefix sums for scoring and checks five targets per band by direct summation. It trains no network.

In results.json the example fields are n, number of directions, product, single relaxed wire, proper-face forecast, corrected forecast, all-direction forecast, old approximation, and signed correction. Each relative MSE divides by the squared norm of the target. The old approximation uses an additional smaller row. It scored better than the two-face-direction forecast on six bands out of seven. At the largest cutoff the proper-face relative MSE was 0.00017626 versus 0.00009756 for the old approximation and 0.88722 for shuffled forecasts. The sum of absolute errors was 0.02542 against a summed reciprocal-product bound of 0.65754. The corrected and all-direction reconstructions agreed with the target within 7e−19 across the seven bands using the common evaluator. This is a finite consistency test, separate from the proof.

## Verification

After building Sweeps in the pinned Nucleus project, run python3 replay.py Multi. The multi.log receipt records the source hash, Lean 4.35.0, Mathlib revision, leanchecker result and 19 theorem audits. Python and the finite counts are outside the kernel replay.
