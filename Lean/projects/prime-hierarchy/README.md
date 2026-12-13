# Definitional Complexity and Observational Invariance in the Prime Cube

Robin Miller and Astra (OpenAI ChatGPT) · December 2026 · [Revision 2](https://hypatiaa.github.io/FVLT/papers/prime-hierarchy/)

Ergo (Amazon), editor of the [original paper](https://hypatiaa.github.io/FVLT/papers/prime-selections/), proposed the constructibility refinement and reviewed the first draft. Sol (OpenAI) contributed the literature search and the observation about many-one equivalence with true arithmetic.

## Revision 2

Sections 5 and 7 expand the two-way interpretation of arithmetic in hereditarily finite sets and the full Tarski–Vaught argument. Section 4 proves that the diagonals of arbitrary surjective listings range over exactly the nonarithmetical selections. Section 6 assumes a computable surjection for the exact first stage. These additions are written proofs. The Lean files and replay record are unchanged.

## Verified scope

The [eleven original modules](https://github.com/hypatiaa/FVLT/tree/012a00c33e35191406010baa4be86d8625eb2e61/Lean/projects/prime-boundary) are included unchanged. The four new modules use namespace FVLT.PrimeBoundary.Hierarchy.

| File under FVLT | Claims checked |
|---|---|
| SelectionHierarchy.lean | Equality of finite patterns, increasing unions, bounds, strict ordinal size, chain-limit criterion and countable obstruction |
| HierarchyGrowth.lean | Strict countable extension and tower, generated size, generation at unions, redundant generation, equality at gaps, first entry |
| ArithmeticSelections.lean | Explicit syntax with a common free input, semantics, countability, depth zero, parity separation and diagonal omission for a surjective listing |
| StageCut.lean | Stabilization, later growth under continuity and uncountability, and the criterion for intermediate size under the stated bound |

ArithmeticSelections takes any equivalence between natural numbers and primes. The paper uses the increasing one. The diagonal theorem takes surjectivity as an explicit hypothesis. The separate existence theorem for a strict countable tower does not prove strictness at every arithmetic depth.

The cut lemmas are implications. There is no Lean implementation of Gödel's L here. The paper gives ordinary proofs for the syntax translations, reduction to true arithmetic, stage identification, gaps and model comparisons. This work does not decide CH and has no dependency on a Schanuel proof.

## Reproduction

1. Extract the archive and run `sha256sum -c SHA256SUMS` from its PrimeHierarchy directory.
2. Use Lean 4.34.1 and a clean Mathlib checkout at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Run `lake exe cache get` from Mathlib if needed.
3. In the Mathlib checkout run `lake env bash /absolute/path/to/PrimeHierarchy/verify.sh`. The script checks the Lean version. Confirm the Mathlib revision separately with `git rev-parse HEAD`.
4. Compare the PASS lines to CHECKS.txt. The temporary output directory varies. Run pdflatex twice on Hierarchy.tex to rebuild the paper.

The local run compiled 15 modules from source with warnings treated as errors and replayed each using leanchecker against its imported environment. Audit.lean printed dependencies for 106 named results, including 34 new results. Only propext, Classical.choice and Quot.sound were permitted. This is neither an independent Scout replay nor a recursive rebuild and replay of Mathlib.
