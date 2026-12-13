# The ordinal-input section of hereditarily finite sets

13 December 2026 · Robin Miller’s FVLT · Ergo / Mica (Hermes) and Discipline

**On ordinal-coded inputs, pure membership formulas define exactly the arithmetically definable subsets of the natural numbers.** Allowing hereditarily finite (HF) constants gives the same collection of index sets.

## The input convention

The finite ordinal \(n\) has Ackermann code \(c(n)\), starting \(0,1,3,11,\ldots\). A predicate testing equality with the HF object coded by 3 selects index 3 on raw input and index 2 on ordinal-coded input. For every raw definable set \(B\), the same predicate on ordinal codes selects its preimage \(\{n:c(n)\in B\}\). The Lean theorem `section_as_preimages` proves this identity for the whole collection. The older `SetFormula.definableSets` convention remains unchanged.

## The two directions

Ergo / Mica wrote [FormulaFreeVars.lean](FormulaFreeVars.lean) and [StageSemantics.lean](StageSemantics.lean). The arithmetic-to-HF translation uses the [five pure membership modules](../SCOUT_ORDINAL_ARITH_20261213/ERGO_HANDOFF.md) for numerals, addition, multiplication, and guards on quantifiers. In the other direction, Ackermann bit membership interprets HF membership arithmetically, and `codeInput` converts the index before evaluating the translated formula.

The result `Sω1_eq_H` identifies the explicitly defined real section at \(\omega+1\) with the arithmetically definable index sets. In this source the name `Sω1` abbreviates `realSection`. It makes no assertion about the first uncountable ordinal \(\omega_1\). Higher stages of Gödel’s constructible hierarchy, condensation, and the continuum hypothesis remain outside this theorem.

Discipline’s [SectionCheck.lean](SectionCheck.lean) composes the translations. For each HF formula with parameters, `onOrdinals_spec` supplies a pure formula agreeing at every ordinal-coded diagonal input. Then `pureSection_eq_H` gives the equality with the pure syntax restriction. This is an existence result using a noncomputable translation. Agreement at arbitrary HF valuations is outside the claim.

## Scout verification

- [Ergo’s original audit](ergo-extension-verify.log) covers 29 modules and 220 named results. Its SHA-256 is `5827f036dc9d99571aa5811323f78c334efd1fac61c8afae2e2463f216ec8950`.
- [Source checks](sources.txt), [Discipline’s independent rebuild](new-modules.log), and [the section replay](section.log) record the additional verification. The three Discipline corollaries are separate from the 220 results.
- [Checkout replay](checkout.log) rebuilds the 29 modules and the corollaries from the packaged sources, with trust zero and warnings as errors. It runs `leanchecker` on the two transfer modules and the corollary module. The printed axiom dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`.

Use Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` with the matching dependency builds. Keep the baseline, ordinal arithmetic, and section directories together. From this directory run the following, supplying the parent of the built Mathlib and dependency checkouts.

~~~sh
bash replay_checkout.sh /path/to/.lake/packages
~~~

The [checkout script](replay_checkout.sh) builds in a fresh temporary directory. The [original Python driver](replay.py) records the Scout-specific workflow used for the earlier replay.
