# When do finite Gram pairings detect motion?

Let the columns of F be the marked vectors, the columns of Y their proposed images, and the columns of P a separately chosen collection of probes. All matrices have complex entries. H is the matrix of the pairing. Fixing the probes and changing the marks changes their pairings by

```text
R = Pᴴ H Y − Pᴴ H F = Pᴴ H (Y − F).
```

For a linear transformation g, set Y = g F. Pointwise fixation of the marked vectors is equivalent to g F − F = 0. A zero residual says that every displacement column belongs to the kernel of Pᴴ H. The row identity holds for every H and g. Choosing P = F recovers the marked-vector Gram test.

## Recovery hypotheses

- `recover_on_subspace` proves Y = F when R = 0, all displacement columns belong to a chosen subspace V, and the map v ↦ Pᴴ H v is injective on V.
- `coefficient_kernel_iff` assumes a representation Y − F = S C in a matrix of allowed directions S. It proves R = 0 exactly when every coefficient column lies in the kernel of Pᴴ H S. S may have redundant columns. A nonzero kernel coefficient represents actual motion only if S sends it to a nonzero displacement.
- `recover_coefficients` proves both C = 0 and Y = F when Pᴴ H S has a left inverse and R = 0.

## Two-dimensional hyperbolic example

Take H = [[0,1],[1,0]], g = diag(2,1/2), and P = F = (1,0)ᵀ. The proofs check Hᴴ = H, H² = I, and gᴴ H g = H. The mark moves to (2,0)ᵀ. Its displacement (1,0)ᵀ pairs to zero with the probe. Thus even a nonsingular Hermitian form and an isometry can give an invisible displacement. The comparison here holds the first argument fixed.

These are finite-dimensional results. Applying them to a specific arithmetic stabilizer requires identifying the probes, the possible displacements, and the appropriate separation property in that setting.

## Replay

Use the included Lean toolchain and pinned mathlib revision in `lakefile.toml`.

```sh
lake update
lake exe cache get
lake build
lake env leanchecker GramPairing
lake env leanchecker GramAudit
```

For an existing installation with the same mathlib revision, run the following from this directory within its Lake environment. The recorded replay used this route.

```sh
export LEAN_PATH=".:${LEAN_PATH}"
lean -j2 -DwarningAsError=true -o GramPairing.olean GramPairing.lean
leanchecker GramPairing
lean -j2 -DwarningAsError=true -o GramAudit.olean GramAudit.lean
leanchecker GramAudit
sha256sum GramAudit.lean GramPairing.lean
```

`REPLAY.txt` records the kernel checks, revision, source hashes, and axiom reports for all 13 theorems.
