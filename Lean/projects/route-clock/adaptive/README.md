# Three retrospective clock readings at 720720

19 December 2026

The [route clock](../README.md) adds the current divisor before each prime move. Suppose a log lets us retrieve exact cumulative times after steps 2 through 9. The final time is free. How many earlier entries do we need to read to recover the ten moves?

If positions must be chosen once for every route, the [fixed schedule](../Upper.lean) needs four readings. If we see the final time before choosing positions, three suffice in the worst case. Letting each answer change the next question gives no further reduction at this atom. The second experiment assumes random access to previous readings. It does not establish a three-register online recorder or a minimum bit cost.

## Why three are necessary

Five routes finish at time 102321. At each permissible step there are at most two answers among these five routes. Two queries therefore distinguish at most four leaves, even if the second query depends on the first answer. Here are three positions that distinguish all five. The [full traces](replay.txt) give every available answer.

| Route in trace | Step 2 | Step 4 | Step 7 |
|---|---:|---:|---:|
| 0 | 3 | 21 | 1521 |
| 1 | 3 | 51 | 1521 |
| 2 | 3 | 51 | 5301 |
| 3 | 6 | 51 | 1521 |
| 4 | 6 | 51 | 5301 |

## All 75,600 routes

A fibre is the set of routes sharing one final time. The two strategies agree on the minimum worst-case depth in **each** of the 64,480 fibres.

| Earlier readings | Positions fixed after final time | Fully adaptive |
|---:|---:|---:|
| 0 | 54,812 | 54,812 |
| 1 | 9,333 | 9,333 |
| 2 | 334 | 334 |
| 3 | 1 | 1 |

Under the uniform distribution on routes, with each fibre restricted to its own optimal depth, asking the full schedule costs 21,901 readings summed over all routes. Choosing the best order and stopping when the route is known costs 21,501. Fully adaptive stopping matches this. This is a [Python cost calculation](cost.py) with [recorded totals](costs.txt).

## What Lean verifies

- [AdaptiveCore](AdaptiveCore.lean) proves that the Boolean search answers exactly the decision-tree question. Restricting the route population preserves solvability. A separating fixed schedule is a legal strategy.
- [Depth720720](Depth720720.lean) checks the ten-step depth. [Census720720](Census720720.lean) proves enumeration and coverage, proves the five-route obstruction and the three-position witness by kernel reduction, and derives optimality conditional on the finite upper check. In particular, **lower720720** needs no native computation axiom.
- [NativeChecks](NativeChecks.lean) evaluates that upper check, the counts, the hard fibre size, both histograms, and the pointwise comparison using **native_decide**. The combined theorem **optimal720720** additionally trusts Lean's compiler for the upper check. Full kernel reduction of the census exhausted the stack. A successful leanchecker pass does not remove the native axioms.
- [Audit](Audit.lean) prints the dependencies of 32 public theorems. The [receipt](receipt.txt) includes source hashes, compiler versions, leanchecker results, axiom lists, and the separate Python run. The supplied candidate proofs were adjusted for Lean 4.36.0, including simplification, equality orientation, and Boolean conjunction handling.

## Reproduce

With Lean 4.36.0, leanchecker, Python 3.12, and GNU coreutils on PATH, run `bash verify.sh` in this directory of the FVLT checkout. The [script](verify.sh) builds in a fresh temporary directory and uses the three route-clock modules one level up. The original dependency revision was [5700bcd](https://github.com/hypatiaa/FVLT/tree/5700bcd8c01da0e8e59276320ef0d0b04494ba1c/Lean/projects/route-clock).

The [enumerator](replay.py) regenerates the [certificate](certificate.json) and [summary](summary.json). The script checks their hashes against the saved files before running [tests](test_replay.py), [certificate verification](verify_certificate.py), and the stopping-cost comparison. Python and Lean are separate implementations. The Lean proof never imports a Python verdict.
