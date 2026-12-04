# The degreewise projection on the completed Fock space

In particle degree `r`, a coefficient array is indexed by two `r`-tuples of primitive frequencies. Simultaneously permuting the slots of both tuples is the symmetry of a state on the paired labels. Independently permuting the slots of the two tuples defines a subspace of that simultaneous block. `independent_eq_span_symmetricProducts` identifies it exactly with the span of products of separately symmetric factor arrays. The dual CRT reindexing commutes with simultaneous slot permutations for every positive coprime pair of periods.

`completedProjection` is a complex continuous linear map on the full Hilbert space of square-summable simultaneous states. It acts in every degree by the orthogonal projection onto the independent subspace. Its range is exactly the square-summable sequence of equal-degree factor blocks. It is idempotent and self-adjoint, its operator norm is at most one, and it fixes degree one. `completedProjection_error_le` directly bounds the effect of truncating an infinite state by the norm of the omitted input.

The construction uses complex coefficient arrays with the Hilbert norm inherited from ordered tuples. The factor spaces use the same convention. The range takes equal particle degrees in the two factors. The earlier [dual projection module](https://github.com/hypatiaa/FVLT/blob/05ace8dff25322467a65bfe1a0bd7f8513b29abc/Lean/projects/one-particle-fock/dual-projection/DualProjection.lean#L52) proves the degree-one dimension obstruction to factoring the whole space by total particle number.

## Nucleus replay

Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The four modules compiled with `-DwarningAsError=true`. The strict target kernel checker replayed all 80 target constants against the pinned imported artifacts. The receipts report zero unsafe declarations, zero partial declarations, and zero failures. All audited axioms are among `propext`, `Classical.choice`, and `Quot.sound`.

| Module | Target constants | Evidence |
|---|---:|---|
| `FockSectors` | 15 | [Lean](FockSectors.lean) · [Kernel receipt](FockSectors.kernel.json) |
| `FockFactorSpan` | 9 | [Lean](FockFactorSpan.lean) · [Kernel receipt](FockFactorSpan.kernel.json) |
| `FockHilbertProjection` | 18 | [Lean](FockHilbertProjection.lean) · [Kernel receipt](FockHilbertProjection.kernel.json) |
| `FockDegreewiseProjection` | 38 | [Lean](FockDegreewiseProjection.lean) · [Kernel receipt](FockDegreewiseProjection.kernel.json) |

Compile the modules in the displayed order with their directory on `LEAN_PATH`, alongside the already replayed `DualCRT` import in the parent project. The pinned `DualCRT.lean` SHA-256 is `8cccbebb373d1923253e6c1d6b6b2c49dccf5070723f997ade57acf0ad014339`. [Parent replay](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DUAL_REPLAY.txt) · [Package checksums](SHA256SUMS.txt)
