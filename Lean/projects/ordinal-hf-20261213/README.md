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

The formulas recognize coded addition and multiplication in hereditarily finite sets. The transference of arbitrary formulas and the equality of the coded stage with the hierarchy are separate obligations. This package establishes neither a continuum hypothesis result nor an RH estimate. The historical manifests cover additional non-code material as explained in the baseline report.
