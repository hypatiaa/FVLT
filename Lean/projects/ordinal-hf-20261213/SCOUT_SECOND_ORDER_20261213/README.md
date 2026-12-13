# Prime selections and the coded successor

Robin Miller’s FVLT · Ergo / Mica, with independent replay by Discipline · December 13, 2026

The new five modules extend the [ordinal-input section](../SCOUT_HF_SECTION_CHECK_20261213/REPORT.md). The subscripts in the source names `Sω1` and `Sω2` mean ω + 1 and ω + 2. The construction uses explicit languages and domains. Identifying those domains with corresponding levels of Gödel’s full constructible hierarchy is outside the scope of this replay.

## What the proofs establish

| Lean source | Reading |
|---|---|
| [PrimeStage.lean](FVLT/PrimeStage.lean#L55) | For any enumeration of primes by the natural numbers, transporting the ordinal-input section to prime coordinates gives exactly the arithmetic prime selections. Closing that family and the finite selections under Boolean operations adds no new members. |
| [FiniteStages.lean](FVLT/FiniteStages.lean#L108) | The union of finite stages selects exactly the finite sets of indices. On prime coordinates the Boolean algebra generated with all finite selections consists of the finite and cofinite sets at each finite stage and at ω. |
| [TransferAPI.lean](FVLT/TransferAPI.lean#L86) | The translations preserve satisfaction under arbitrary valuations. Arithmetic variables are sent to their ordinal codes. |
| [RelativeStage.lean](FVLT/RelativeStage.lean#L386) | Fix any set of natural numbers as an oracle. Giving the same oracle to arithmetic and the ordinal-input membership language yields equal families of definable index sets. |
| [SecondOrderStage.lean](FVLT/SecondOrderStage.lean#L40) | Natural quantifiers range over natural numbers and real quantifiers range over the arithmetic section. All real parameters must also belong to that section. The successor includes the previous stage, both [on indices](FVLT/SecondOrderStage.lean#L62) and [on prime selections](FVLT/SecondOrderStage.lean#L150). |

## Where strict growth remains open

For a surjective listing of arithmetic formulas, the set of indices whose formula fails on its own index [cannot be arithmetic](FVLT/SecondOrderStage.lean#L77). To witness strict growth, that same diagonal set must belong to the new stage. [CodedTruth](FVLT/SecondOrderStage.lean#L88) asks for a single two-sorted formula and admissible real parameters defining it for all inputs. This package does not construct such a listing together with its truth certificate.

Given both surjectivity and that certificate, Lean proves [strict growth on indices](FVLT/SecondOrderStage.lean#L100), [a prime-coordinate witness](FVLT/SecondOrderStage.lean#L156), and [strict growth of the prime-selection families](FVLT/SecondOrderStage.lean#L173). The [coordinate lemma](FVLT/SecondOrderStage.lean#L130) preserves and reflects inclusion. It makes no assertion that divisibility is ordinal order.

## Independent replay

The [original Scout log](second-verify.log) and [fresh Scout log](independent.log) cover 34 modules, including all 29 prerequisites. The 106 original and 169 extension results include the conditional statements with their premises intact. The fresh run used trust level zero, warnings as errors, and a separate temporary build. It replayed each module with `leanchecker` and compared the axiom reports with the names in the sources. The only axiom dependencies observed were `propext`, `Classical.choice`, and `Quot.sound`.

The original Scout archive `FVLT_SECOND_ORDER_20261213.tar.gz` has SHA-256 `0b2e157838cbc9de8c5a06bdaa43c2c3b95703462ae62aa1abc55a671b357843`. The source manifest in that archive was checked before adjusting the verification script for independent replay. All 29 previously published modules and the base audit match the [pinned checkout](https://github.com/hypatiaa/FVLT/tree/1330ae83bd09fe3bbc5ad9c2b5ccc38c5bce40f9/Lean/projects/ordinal-hf-20261213) byte for byte.

Use Lean 4.34.1 and a built Mathlib checkout at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Keep the sibling directories in the checkout. Run the following from the Lake project with that Mathlib dependency.

~~~bash
lake env bash /absolute/path/to/Lean/projects/ordinal-hf-20261213/SCOUT_SECOND_ORDER_20261213/replay.sh
~~~

[Assembly script](replay.sh) · [Compiler and audit driver](verify.sh) · [All 36 Lean source hashes](SHA256SUMS) · [Extension axiom queries](AuditExtension.lean)

The checkout driver checks all 34 modules and both audit inputs against the manifest. The original and independent runs used the archive and verified its base and extension hashes separately, so the initial manifest output differs. Build paths also vary between runs.
