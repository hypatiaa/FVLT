# Where the two OpenAI zero-free theorems attach

The real-zero theorem attaches to the atlas character χ₄. The complex half-plane theorem attaches to the right-hand part of `EveryCharacter`. Its zeta specialization also supplies the exact input to the FVLT fixed-strip energy theorem. [Pinned OpenAI real-zero theorem](https://github.com/hypatiaa/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean#L11) · [Pinned OpenAI half-plane theorems](https://github.com/hypatiaa/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean#L19)

| Input | FVLT conclusion | Scope |
|---|---|---|
| One constant c > 0 for all real zeros of primitive, nonprincipal real characters | A real zero β of the atlas's χ₄ with 0 < β < 1 satisfies β ≤ 1 − c/log 4 | The proof uses the existing χ₄ and its primitivity and proves that its values are real. [Character specialization](CharacterFourMap.lean) |
| All Dirichlet L-functions are nonzero for Re(s) > 7/8, away from the principal pole | The same exclusion holds for χ₄ at every complex height. For all characters the outstanding part of the atlas criterion is exactly 1/2 < Re(s) ≤ 7/8 | The line Re(s) = 7/8 belongs to the outstanding strip. [Exact split](FourierMap.lean) |
| Zeta is nonzero for Re(s) > 7/8 | For each fixed B ≥ 1 and ε > 0 the mean squared prime-phase norm is at most C X^(7/4+ε) | The FVLT theorem doubles the strip exponent. [Prime-phase theorem](FourierMap.lean) |
| The same zeta input and the B2 conductor identity | For each B and ε > 0 the total conductor energy satisfies the same bound, uniformly in every positive host L divisible by 1 through X | B2 identifies the total with arithmetic energy. The independent RH criterion requires exponent 1+ε for every ε > 0. [Conductor theorem](ConductorMap.lean) |

There is also a direct comparison between the two upstream statements. For a real zero the complex half-plane result gives β ≤ 7/8. Since q ≥ 3, this implies the real-gap inequality with the explicit uniform choice c = (log 3)/8. The separate real-zero source quantifies existentially over c. [Comparison proof](ZeroDomains.lean)

## Verification

Nucleus compiled and kernel-replayed `ZeroDomains`, `CharacterFourMap`, `FourierMap`, and `ConductorMap` with Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The seven audited conclusions use only `propext`, `Classical.choice`, and `Quot.sound`. Their hypotheses are explicit. [Character and phase replay](NUCLEUS_REPLAY.log) · [Conductor replay](CONDUCTOR_REPLAY.log)

OpenAI pins Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The source adapter imports the upstream solution declarations directly. The joint entry point applies those declarations to the FVLT bridges. A common-toolchain build and kernel replay of these two files are pending. The published replays above cover the receiving FVLT implications. [Source adapter](OpenAIInputs.lean) · [Joint entry point](Joined.lean) · [Upstream toolchain](https://github.com/hypatiaa/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/lean-toolchain)

[Primitive conductors, complete alignment and a fixed-character loss](middle/README.md)
