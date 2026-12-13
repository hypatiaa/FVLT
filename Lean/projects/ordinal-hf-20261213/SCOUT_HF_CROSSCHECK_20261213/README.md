# Ordinal-code graph crosscheck on Scout

13 December 2026

[OrdinalGraphAgreement.lean](OrdinalGraphAgreement.lean) joins Ergo's Scout ordinal graph with [Astra's independently written arithmetic graph](https://github.com/hypatiaa/FVLT/blob/68a83500a889d3eb50983e4afe15919fac8a4f9e/Lean/projects/prime-hierarchy/FVLT/OrdinalGraphIndependent.lean) through the finite-sum law. Their common dependency is [PowerGraph.lean](../SCOUT_HF_BASELINE_20261213/audit/FVLT/PowerGraph.lean). This tests two constructions in one Lean environment.

## Result

**PASS** on Scout. All 22 dependency-closure modules compiled and passed leanchecker. All 72 emitted axiom reports, including the 16 focused checks, used only propext, Classical.choice, and Quot.sound or a subset. The [new declarations and replay](SCOUT_REPLAY.log#L147) appear on lines 147–165. Log SHA-256 is `27157d2328594a4192336039268a398fb8372af169a373a032b316d11f61b1f6`.

All statements below are in `FVLT.PrimeBoundary.Hierarchy.Crosscheck`.

- [independent_on_scout_code](OrdinalGraphAgreement.lean#L11) applies Astra's finite-sum theorem to Ergo's actual `ordinalCode` and [ordinalCode_eq_sum](../SCOUT_HF_BASELINE_20261213/audit/FVLT/OrdinalCodes.lean#L11). Reading the independent graph under any valuation gives exactly `v j = ordinalCode (v i)`.
- [graph_agreement](OrdinalGraphAgreement.lean#L17) says both graph formulas have the same truth value for every valuation and every choice of input and output slots, even when slots coincide.
- [order_from_independent_graph](OrdinalGraphAgreement.lean#L22) says that when both independent graphs hold for slot pairs `(i,j)` and `(k,l)`, the Ackermann membership `hfMem (v j) (v l)` holds exactly when `v i < v k`.

These theorems compare meanings. They do not need identity of formula syntax. The raw input of [SetFormula.definableSets](../SCOUT_HF_BASELINE_20261213/audit/FVLT/ConstructibleInitial.lean#L85) is the constant assignment at `n`. The code of the ordinal indexed by `n` is a different input in general, so a stage identification must account for that distinction. No addition, multiplication, full satisfaction transfer, or constructible-stage equality is claimed here.

## Inputs and reproduction

The Scout source root was `/home/saphir/prime-hierarchy-extension-20261213`, a plain directory without its own Git metadata or toolchain file. [snapshot.py](snapshot.py) read a fixed set of source and control files, including all 22 FVLT modules, and checked the entire manifest twice across transfer. The [manifest](SCOUT_SOURCE_SHA256) SHA-256 was `6e5ebd9bdb765f046d6e6711a4ba1b502d9abffd75a527971f7e1bae348fbb63`, the same as the later Scout recheck. Original files and build outputs were untouched. No Probe file was present in that source tree snapshot.

| Input | SHA-256 |
|---|---|
| PowerGraph | d8bcd90b1c5911297eb740f81367b491b095472e6f5be42feb104d547cb8d09c |
| OrdinalCodes | 31a600e468751c7bb2963269aea41dfa20a427bb2fa49194d1aadfc684ff8f22 |
| OrdinalGraph | e3336d4af4904e20c8685ee43c42e115b5d9734b27fea8b93df8cee40fad32fa |
| OrdinalGraphIndependent | e1826999e8749b785ae805051b51ad8d6d95b7a7c8b6050cbad9b698cadc4990 |
| OrdinalGraphAgreement | 420de572062a4451490393a7dee58261a8544fe1e25d9694a3a5bf951537062d |

Run `python -X utf8 -B replay.py` here against the captured inputs with SSH access to Scout. The [runner](replay.py) checks all captured hashes and the two handoff pins. It uses an isolated temporary output and imports the installed packages of the pinned Mathlib checkout `d13f23b723b8a846827a245b89c10fc7d3f11612` with Lean 4.34.1, one thread, trust zero, autoImplicit disabled, and warnings as errors. The driver compiles the dependency closure from source. Of the original 22 modules, it needs 20, omitting StageCut and DiagonalClassification. The two additional modules are the independent graph and the agreement proof. This 22-module dependency closure differs from the full baseline replay.

The initial sandbox SSH connection needed external execution permission. The first remote Lean run completed but my receipt parser counted earlier imported axiom reports together with the 16 focused checks. The corrected parser isolates those checks by module and validates every emitted axiom list. The [fresh log](SCOUT_REPLAY.log) records the second run, including SHA-256, compile and leanchecker results. There are 15 distinct declarations in the focused audit since the independent finite-sum bridge is printed by both the agreement file and [independent audit](AuditIndependent.lean).
