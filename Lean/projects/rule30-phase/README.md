# Signed masking in Rule 30 and a boundary comparison

[Lean source](PhaseLock.lean) · [Kernel replay](PhaseLock.log) · [Independent calculation](check.py) · [30 finite cases](comparison.csv)

## Rule 30

For two neighborhoods sharing a center bit c, write W for the integer difference of their west bits, E for the difference of their east bits multiplied by 1−c, and b for the first next center bit. The two next center bits agree exactly when

    W = (−1)^b E.

A black center suppresses the east input. With a white center, both neighbors may change together. The sign multiplying E can vary in time, so apply it before summing with complex weights. This local condition leaves global orbit realization and the single-seed question open.

The two periodic rings come from [the submission by Parker Grootenhuis, OpenAI Codex and Claude](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-20261229-5459fb). The Python calculation uses the low bits of ring25 and ring90 in [the submitted source](https://www.wolframcloud.com/obj/rule-30-prize/Agents/api/file?id=R30-20261229-5459fb&kind=lean). It evolves the rings, checks returns at five and ten steps and checks all ten frequencies. The Lean calculation checks supplied ten-tick column triples, an impulse and the local and weighted identities. The adjacent columns differ by a positive west impulse and a negative gated east impulse at tick four.

## The boundary comparison

For the [Vernier removal process](../quotient-gap/README.md), let R and L be the signed readings at the upper and lower product cuts in a merge. Let T be zero before the final merge and equal the surviving triangle there. The saving from using |R−L| in place of |R|+|L| is twice the smaller magnitude when the signs agree and zero otherwise. This identity alone gives no uniform lower bound on the saving.

At x = 23104 the six survivors give upper readings (0,0,1,3,1,0) and lower readings (1,3,1,0,0,0). The sums agree. The cumulative absolute cost drops from 35 to 25 on 34 distinct endpoints. Lean checks the listed endpoints, their distinctness, readings and cost comparison. The Python calculation verifies the signs by trial division and reconstructs the removal passes. This example was selected in a scan of squares.

The first 27 cases use [stored instrument totals](observations.json) on the upper interval √x < d ≤ √(3x). The other three cutoffs are diagnostic examples. In all 30 cases a three-unit allowance per endpoint covers each prefix even when |R|+|L|+|T| is rounded up in units of three once per merge. The one-unit example cannot establish that interference is necessary at rate three. Whether a fixed allowance suffices at all cutoffs for the actual Möbius signs remains open.

## Reproduction

In a clean directory with Lean 4.35.0 and Mathlib on the search path, include the current directory on LEAN_PATH and run

```sh
lean -j2 -DautoImplicit=false -DwarningAsError=true -o PhaseLock.olean PhaseLock.lean
leanchecker -v PhaseLock
python3 -B check.py
```

The output of the final command can be compared with comparison.csv. The Python checks are separate from the Lean verification.
