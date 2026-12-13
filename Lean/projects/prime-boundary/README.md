# FVLT · From finite prime support to the continuum

Start with [Boolean generation and the cardinal spectrum](BOOLEAN.md) for the three new modules. The bundle includes the five previous modules unchanged.

See [What finite observations determine](OBSERVATIONS.md) for the two additional modules on finite patterns, closure and limits of squarefree divisibility chains.

The entry point is [FVLT/PrimeBoundary.lean](FVLT/PrimeBoundary.lean), theorem `FVLT.PrimeBoundary.prime_boundary`. All three claims are proved without a Schanuel or continuum hypothesis. Only Mathlib is required.

| Space | Cardinality | Declaration |
|---|---|---|
| Finitely supported rational prime rows | ℵ₀ | sparse_card |
| All rational prime rows | 𝔠 | product_card |
| Subsets of the primes | 𝔠 | subsets_card |
| Boolean functions on the primes | 𝔠 | cube_card |
| Squarefree images in the Boolean cube | ℵ₀ | squarefree_image_card |

The first result counts vectors, not basis elements. Each finite row uses finitely many rational entries. The unrestricted product has cardinality $\aleph_0^{\aleph_0}=2^{\aleph_0}$. The theorem `strict_jump` proves the strict inequality. The theorem `product_aleph_one_iff` says that giving the product cardinality ℵ₁ is equivalent to the continuum hypothesis. It proves neither side of that equivalence.

## The arithmetic content of density

A squarefree natural number is positive. Its bit at a prime is true precisely when that prime divides it. Unique recovery from the product of distinct prime factors gives injectivity. The theorem `bits_range` identifies the image with exactly the functions that are true at only finitely many primes.

Fix any Boolean target and any finite window of primes. Multiply just the primes whose bits are true within that window. The resulting squarefree positive integer agrees with the target throughout the window, including all false coordinates. An all-false window gives 1. For example, the pattern true, false, true, false on 2, 3, 5, 7 gives 10.

The theorem `approximants_tendsto` proves convergence in the product topology as the finite windows grow by inclusion. Thus `squarefree_dense` gives density in the entire Boolean cube. This is a closure statement. The proof does not define infinite products of integers or assert convergence of logarithmic sums.

## Reproduce

Use Lean 4.34.1 and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. The project is standalone relative to Mathlib. It does not import the earlier FVLT project or OpenAI.

1. In the extracted directory, run `sha256sum -c SHA256SUMS` and record its absolute path.
2. In a clean Mathlib checkout at the pinned revision, run `lake exe cache get` if needed.
3. From the same checkout run `lake env bash /absolute/path/to/verify.sh`.

The script compiles into a new temporary directory with warnings treated as errors, checks the printed axiom lists and replays each module with leanchecker against its imported environment. See CHECKS.txt. This is per-module replay. A fresh replay of the entire Mathlib dependency graph is outside this record.
