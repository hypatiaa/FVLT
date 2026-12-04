# Coprime CRT projection on the top conductor

`FVLT.DualCRT.topProjection_product` retains the complex Fourier amplitudes and reconstructs the projected time signal. Its two periods are positive and coprime, including the case where one is 1. It concerns the product of two signals lifted along the residue maps. The existing vanishing theorem for the sum of lifted signals requires both periods to exceed 1.

The parent revision is `5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953`. Nucleus compiled the extension with warnings as errors using Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The strict kernel replay passed all seven target constants against the pinned imports. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`. [Parent replay](https://github.com/hypatiaa/FVLT/blob/5bcaf13a743b2e73c7acfd4f81ab4a2dd3853953/Lean/projects/one-particle-fock/DUAL_REPLAY.txt) · [Build log](BUILD.log) · [Kernel receipt](KERNEL.json)

## Particle-number grading

Write `H_m` and `H_n` for the respective complex primitive one-particle spaces. At periods 720 and 1001 they have dimensions 192 and 720. The first graded piece of `Sym(H_m ⊗ H_n)` has dimension 138240. The first piece of `Sym(H_m) ⊗ Sym(H_n)` under the total particle-number grading is `(H_m ⊗ ℂ) ⊕ (ℂ ⊗ H_n)` and has dimension 912. A grading-preserving isomorphism at these periods would induce a linear equivalence between these first pieces, which would force their dimensions to agree.

`FVLT.DualFock.no_dual_degree_one_linearEquiv` proves this dimension obstruction for the actual primitive Fourier labels using `Module.finrank`. The same first graded piece occurs in the standard completed symmetric Fock construction.

There is a canonical map on all grades. After shuffling the factors in degree \(r\), simultaneous permutations of the two label lists give \(\mathrm{Sym}^r(H_m\otimes H_n)\). Independent permutations pick out its subspace \(\mathrm{Sym}^rH_m\otimes\mathrm{Sym}^rH_n\). The orthogonal projections onto these subspaces have norm at most one, so their direct sum extends to the Hilbert completion. Its range is the equal-degree part of the factor Fock tensor product. This argument describes the all-particle map on paper. The present Lean file handles the first-particle law and the dimension obstruction.
