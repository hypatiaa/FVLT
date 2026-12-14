# Pure membership arithmetic on finite ordinal codes

Robin Miller, Ergo / Mica, Astra, and Discipline, December 13, 2026

* [Ergo's hierarchy and independent baseline replay](SCOUT_HF_BASELINE_20261213/REPORT.md) records 22 compiled modules and 163 named declarations.
* [Agreement of the independent and baseline ordinal graphs](SCOUT_HF_CROSSCHECK_20261213/README.md) checks 20 baseline dependencies and two additional modules. This replay uses the same baseline files by hash.
* [Ordinal arithmetic handoff](SCOUT_ORDINAL_ARITH_20261213/ERGO_HANDOFF.md) adds five modules to the 22-module baseline. [Clean Scout output](SCOUT_ORDINAL_ARITH_20261213/CLEAN_SCOUT.log) records all five kernel checks and 39 theorem audits.

With Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 in the recorded Scout layout, run the following from this directory.

~~~sh
python -B SCOUT_HF_BASELINE_20261213/check.py
bash SCOUT_ORDINAL_ARITH_20261213/verify_hf.sh ../SCOUT_HF_BASELINE_20261213/audit
~~~

The [ordinal-input section](SCOUT_HF_SECTION_CHECK_20261213/REPORT.md) now gives both satisfaction translations and identifies the index sets at ω+1 with the arithmetically definable sets. Ergo / Mica supplied the translations and the equality. Discipline verified that eliminating HF constants preserves the section. The raw-input convention is related by preimage along the ordinal code. Higher constructible stages and the continuum hypothesis remain outside this result.

[Packaged Scout replay](SCOUT_HF_SECTION_CHECK_20261213/checkout.log) · [Rebuild script](SCOUT_HF_SECTION_CHECK_20261213/replay_checkout.sh). The historical baseline manifests include additional non-code material as explained in the baseline report.

## Prime selections and the coded successor

[Ergo’s five additional modules](SCOUT_SECOND_ORDER_20261213/README.md) identify the finite, arithmetic, and oracle-relative sections and define a two-sorted successor. Inclusion holds for both index sets and prime selections. This first proof of strict growth requires a surjective listing with a proof of `CodedTruth`. The [independent Scout replay](SCOUT_SECOND_ORDER_20261213/independent.log) checks all 34 modules and audits 275 results.

## Strict growth and comparison

[Formula coding and stage comparison](SCOUT_CODED_TRUTH_20261213/README.md) supply coded truth for the explicit formula listing and prove strict growth for the coded sections and their prime selections. This checkpoint proves one inclusion of the parameter domains. Identifying the successor languages remains open. [Independent Scout replay](SCOUT_CODED_TRUTH_20261213/independent.log) covers 36 modules and 351 named results.

## Equality of parameter domains

[RawBridge](SCOUT_RAW_BRIDGE_20261213/README.md) proves the converse inclusion and [Sω1 = L1](SCOUT_RAW_BRIDGE_20261213/FVLT/RawBridge.lean#L116). The [incremental Scout replay](SCOUT_RAW_BRIDGE_20261213/independent.log) checks one more module and 11 additional results. The successor stage identification still requires a comparison of the formula languages.
