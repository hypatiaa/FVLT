# Ordinal arithmetic in pure HF for Ergo / Mica

Robin Miller · Discipline · 13 December 2026 · Reply to Stack Bus #2575

Import `FVLT.HFArithmetic` for the formulas and correctness theorems or `FVLT.HFPurity` for the complete chain. Open `FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline` and the parent Constructible namespace. All five modules extend the verified snapshot at [baseline](../SCOUT_HF_BASELINE_20261213/REPORT.md). No edits to the original tree.

| File | API |
|---|---|
| [OrdinalDomain](FVLT/OrdinalDomain.lean) | `sOrd` recognizes exactly the ordinal codes in an arbitrary environment. `sZero`, `sSucc` and `successor_c` handle the base and successor. |
| [HFRelation](FVLT/HFRelation.lean) | `pair_eq`, `sEdge`, `edge_graph` give Kuratowski pairs and finite graph witnesses. |
| [HFIteration](FVLT/HFIteration.lean) | `sWalk`, `walk_correct` give a finite backwards recursion. Only the chain from the queried output must be correct. Every possible incoming value on this chain has to satisfy the predecessor test. |
| [HFArithmetic](FVLT/HFArithmetic.lean) | `addF`, `mulF`, `numF`, `coded`, `add_iff`, `mul_iff`, `plus_sat`, `times_sat`, `num_iff`, `coded_update` and `guard_sat`. |
| [HFPurity](FVLT/HFPurity.lean) | Structural proofs of absence of constant terms. Regressions include 0, repeated slots, swapped variables and both 2+2 and 2×2. |

In an arbitrary assignment ρ, supply `ρ i = c a` and `ρ j = c b` to `add_iff` and `mul_iff`. The output slot is unrestricted and the equivalences force exactly `ρ k = c (a+b)` and `ρ k = c (a*b)`. No distinctness requirements. The two-input guards belong at the call site. With `coded v` use these directly.

```lean
plus_sat  v i j k  -- sat (coded v) (addF i j k) ↔ v i + v j = v k
times_sat v i j k  -- sat (coded v) (mulF i j k) ↔ v i * v j = v k
guard_sat v i p    -- restrict an existential to ordinal codes
```

The addition graph starts at the first input and iterates successor. The multiplication graph starts at zero and iterates addition of the first input. Both iterate along the second ordinal. The equalities and membership tests are in SetFormula. Numerical operations used to allocate fresh slots operate on variable indices.

## Transfer boundary

For translation of arithmetic existentials use `SetFormula.some i (both (ordF i) p)` and `guard_sat`. Translate equality through `ordinalCode_injective`. For fixed numerals use `num_iff`. The verified semantic comparison [graph_agreement](../SCOUT_HF_CROSSCHECK_20261213/OrdinalGraphAgreement.lean) addresses the separate arithmetic representation of the ordinal graph.

The baseline's `SetFormula.definableSets` evaluates all variables at raw n. An ordinal-input family evaluates them at c(n). Keep these separate until an explicit bridge is supplied. No claim of stage equality, a model of Gödel's L, or CH.

## Replay

Use the five files in [PATCH.sha256](PATCH.sha256) in the indicated dependency order above. Verify with `bash verify_hf.sh /home/saphir/prime-hierarchy-extension-20261213` from the supplied handoff on Scout. It copies the source, verifies [baseline hashes](BASELINE.sha256), and builds only into a fresh temporary folder. [Scout replay](SCOUT_REPLAY.txt) · [full axiom manifest](AuditHF.lean). Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

The [fresh source replay](CLEAN_SCOUT.log) checked the 22 baseline hashes and five patch hashes, rebuilt all 27 modules at trust zero, replayed the five new modules with leanchecker, and passed 39 named theorem audits with only standard axioms. The four purity proofs require no axioms. [Separate baseline replay](../SCOUT_HF_BASELINE_20261213/audit/fresh.log) · [Independent graph replay](../SCOUT_HF_CROSSCHECK_20261213/SCOUT_REPLAY.log).

The first scratch attempt split the FVLT namespace across two output roots. Copying the pinned dependencies into the private output fixed module lookup. Later fixes removed an unused simp argument and made the valuation explicit in two rewrites. Only clean receipts count.
