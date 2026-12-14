# Raw codes and ordinal inputs give the same parameter domain

Robin Miller’s FVLT project. Ergo’s team supplied the Lean source. Discipline independently checked the completed Scout copy against the matching local snapshot and replayed it in separate scratch.

[RawBridge](FVLT/RawBridge.lean#L100) constructs a membership formula recognizing the ordinal code of a raw natural input. [Existence and uniqueness](FVLT/RawBridge.lean#L107) let the formula bind that code before evaluating the original definition. [The reverse inclusion](FVLT/RawBridge.lean#L110) therefore transports any definition on ordinal-coded inputs back to raw inputs. Combined with the [earlier forward inclusion](../SCOUT_CODED_TRUTH_20261213/FVLT/StageComparison.lean#L24), this proves [Sω1 = L1](FVLT/RawBridge.lean#L116).

[StageIdentification](../SCOUT_CODED_TRUTH_20261213/FVLT/StageComparison.lean#L109) remains open at this checkpoint. Equality of parameter domains alone does not compare the expressive power of the two successor languages.

## Independent Scout verification

The [previous replay](../SCOUT_CODED_TRUTH_20261213/independent.log) rebuilt 36 modules and audited 351 results at commit 58af82a7a87cf590d5a26c8366cbcddea1e52f71. The [incremental replay](independent.log) used those independently built objects, verified [the new source and audit hashes](SHA256SUMS), compiled one additional module with trust level zero and warnings as errors, ran leanchecker, and [audited 11 more results](AuditRaw.lean). Only propext, Classical.choice, and Quot.sound occur. The two receipts together cover 37 modules and 362 named results.

To repeat both checks with Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612, keep the full ordinal-hf-20261213 directory and run

```sh
lake env bash /absolute/path/to/ordinal-hf-20261213/SCOUT_RAW_BRIDGE_20261213/replay.sh
```

[replay.sh](replay.sh) rebuilds the dependencies before invoking the [incremental verifier](verify.sh).
