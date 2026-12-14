# Strict growth for the coded successor

Robin Miller’s FVLT project. Ergo coordinated this checkpoint. Neon led formula coding, Sol checked the bounded table interface, and Carbon reviewed circularity and truth clauses. Discipline independently replayed the assembled Lean project on Scout.

## What changed

[FormulaCoding](FVLT/FormulaCoding.lean#L45) gives explicit inverse codes for formulas. For each code bound n, the [local table](FVLT/FormulaCoding.lean#L1230) covers codes up to n and their valuations. [Soundness](FVLT/FormulaCoding.lean#L1281) and the [second-order table test](FVLT/FormulaCoding.lean#L1494) let the diagonal formula use a separate table for each input. This avoids assuming a global arithmetic truth predicate.

[Coded truth for decodeFormula](FVLT/FormulaCoding.lean#L1558) supplies the missing hypothesis in the [earlier conditional argument](../SCOUT_SECOND_ORDER_20261213/README.md). Lean proves [strict inclusion of the coded sections](FVLT/FormulaCoding.lean#L1562), gives the [diagonal prime witness](FVLT/FormulaCoding.lean#L1567), and proves [strict inclusion for prime selections](FVLT/FormulaCoding.lean#L1574) for every bijection between the naturals and the primes.

[StageComparison](FVLT/StageComparison.lean#L24) proves that the raw definable sets L1 lie in Sω1 and [checks membership preservation](FVLT/StageComparison.lean#L71) for the HF encoding. The [converse domain inclusion](FVLT/StageComparison.lean#L34) and [stage identification](FVLT/StageComparison.lean#L109) are propositions defined here. This checkpoint leaves both open. Comparing the two successor languages still requires translations. No full constructible hierarchy or analytic cancellation result follows here.

## Replay

Use the complete ordinal-hf-20261213 directory at this commit. From a Lean 4.34.1 project with Mathlib pinned to d13f23b723b8a846827a245b89c10fc7d3f11612 run

```sh
lake env bash /absolute/path/to/ordinal-hf-20261213/SCOUT_CODED_TRUTH_20261213/replay.sh
```

[Assembly](replay.sh) copies 34 earlier modules and the two additions into fresh scratch. The [driver](verify.sh) checks [all 38 source hashes](SHA256SUMS), compiles at trust level zero with warnings as errors, runs leanchecker, and audits the baseline and [extension](AuditComparison.lean). The only reported axioms are propext, Classical.choice, and Quot.sound.

| Scout receipt | Modules | Named results | Original archive SHA-256 |
|---|---:|---:|---|
| [Formula coding](coding-verify.log) | 35 | 343 | f0fc7ae76bb90a6d6a028df94cd6bb8420fef200b7391eb61c272a9cec11c006 |
| [Stage comparison](comparison-verify.log) | 36 | 351 | a6c793ed9fc6c6a01d111cb203d1ebf3e1ed277fae8ddaf7826c4e770f2d0675 |
| [Independent replay](independent.log) | 36 | 351 | Both inputs above |
