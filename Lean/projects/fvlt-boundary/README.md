# FVLT boundary and conductor theorems

Lean 4.36.0 · Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842

| Result | Exact scope |
|---|---|
| [External zero padding](Boundary.lean) | Removing exterior zeros before a deterministic operation makes its output invariant to leading and trailing zeros. |
| [Vote stability](Boundary.lean) | If a lead exceeds twice the change budget, a loss of at most that budget and a rival gain of at most that budget preserve the lead. Apply separately to each rival. |
| [Weighted normalization and token selection](Normalization.lean) | Adding a frame of weight u and mean s moves an existing mean μ of total weight W by u(s−μ)/(W+u). A zero-weight frame contributes nothing. The strict distance gaps characterize the unique nearest code after the common shift. |
| [Signed interference](Interference.lean) | A full unitary DFT preserves pairings. With constant squared window coverage, the aggregate signed cross term vanishes for orthogonal sectors. All circular shifts give such coverage. The file includes the order-144 sector against all lower orders in period 720. |

These results concern exact arithmetic. They do not guarantee behavior under cropping, filtered bins, floating-point rounding, or ties. They do not establish an asymptotic cancellation bound.

## Replay

Run `bash replay.sh /path/to/project` with an existing Lean 4.36.0 project and the pinned Mathlib checkout built under .lake/packages/mathlib. [Replay evidence](replay.txt) includes source SHA-256 hashes, toolchain and Mathlib revisions, and the axiom dependencies of 21 declarations. The script treats warnings as errors.
