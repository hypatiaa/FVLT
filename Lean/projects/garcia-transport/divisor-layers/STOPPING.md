# García cores · how early can we stop?

[Lean source](proof/CoreStopping.lean) · [Nucleus replay](proof/stopping.log) · [Original recurrence](proof/Cores.lean)

For a prime q coprime to 6 and d, start at positive scale r. Read the visible core C_d at r, qr, …, q^(k−1)r with coefficients (q+1)^(-i). Call that sum R_k. It is the existing recover function with zero terminal value.

## Exact recovery

The omitted term is exactly

    C_{dq}(b,r) − R_k = (q+1)^(-k) C_{dq}(b,q^k r).

Thus recovery is exact precisely when the final core vanishes. The test q^k r ≥ b guarantees this without inspecting the hidden value. The earlier r+k ≥ b guarantee remains true. At s = q^k r > 1 and b = s+1, the single surviving index 1 contributes (s−1)/(s+1) to the final core, so the estimate strictly undershoots. This is sharp at the adjacent height. Earlier accidental zeros are possible.

## A budget fixed before the reveal

Each eligible summand has absolute value at most r/b and there are at most floor(b/r) slots for b positive. Empty support handles b = 0. Thus |C| ≤ 1 and the absolute error is at most (q+1)^(-k).

For a ready list Q of distinct primes coprime to 6 with product j, shortRead truncates each prime at its own depth K(q). The sum of the individual caps is cost. Stability multiplies this by at most the product of (1+1/q). The outer attenuation reduces the combined bound to cost/j.

For one slot per (j,p), jp ≤ X with j,p positive, arbitrary anchor B(j,p), and |w(j,p)| ≤ 1, aggregate_short gives

    sum of absolute weighted, attenuated truncation errors ≤ 24 √X

provided each slot has cost ≤ 3/√p. This hypothesis uses only the chosen depths and indices. One sufficient schedule for a list of length m > 0 chooses the least k ≥ 0 with 9(q+1)^(2k) ≥ m²p for each prime. Each term then costs at most 3/(m√p). Empty lists cost zero. The schedule is an elementary corollary explained here. Lean takes the sum condition directly.

For example, q = 5 and b = p = 625 at r = 1 allow two readings for this budget, versus four for guaranteed exact recovery and 624 for the old sufficient cutoff. These are sufficient depths, not lower bounds on all possible decoders.

## What remains open

The triangle inequality transfers a signed bound in either direction at additive cost 24√X for these slots. This controls the error without any principal-window estimate. The signed sum of the shortened predictions still needs its own estimate. No cancellation theorem for that sum or for the entire band is asserted.

## Replay

Use the same compiled Cores dependency as in the receipt, with Lean 4.35.0 and Mathlib at the recorded revision. From the proof directory with those dependencies on LEAN_PATH, run lean --trust=0 -DwarningAsError=true -o CoreStopping.olean CoreStopping.lean and leanchecker -v CoreStopping. The receipt lists the axioms of all nine new theorems. It records a module replay using existing dependencies.
