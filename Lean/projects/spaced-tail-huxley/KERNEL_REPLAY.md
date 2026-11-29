# Logarithmic kernel replay

The ordinary and sixth-power estimates share the integer-endpoint kernel in `LogKernel.lean`. Its two public bounds are `SpacedTail.logKernel_near`, with constant 48 for `|t| ≤ N`, and `SpacedTail.logKernel_bound`, with one absolute constant for every `N : ℕ` and `t : ℝ`. Both sum over `N < n ≤ 2N` with the phase `exp(i t log n)`.

The analytic imports are the first-derivative estimate `Salt.ExpSum.zeta_block_kusmin` and the second-derivative specialization `k = 2` of `Salt.ExpSum.zeta_block_vdC`. The latter bounds the block by a constant times `N √λ + 1/√λ`, with `λ = t/(2π(2N+2)²)`. For `t ≥ N ≥ 2`, both terms are bounded by absolute multiples of `√t`. Complex conjugation handles the sign of the frequency.

## Source and license

The seven files in `vendor/salt/Salt/ExpSum/` are unmodified sources from Jason Hickey's Salt repository. Their original per-file copyright and author notices are retained. The upstream root Apache 2.0 license is at `vendor/salt/LICENSE`. The file manifest at `vendor/salt/SHA256SUMS` records the SHA-256 hashes of the Git blobs' contents and the license text. [Pinned upstream source tree](https://github.com/jyh/salt/tree/763c222045e7b519ad0c35e042a9cbedb57584e0/Salt/ExpSum)

## Offline verification

From Linux, run `bash replay-kernel.sh /path/to/project` with an existing mathlib project whose compiled packages are under `.lake/packages/*/.lake/build/lib/lean`. The tested project on Nucleus is `~/rule30_prize_research_2026_10_26/Rule30PrizeKit`, the default argument. The script checks Lean 4.35.0 and mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Set `LEAN_BIN` to an absolute executable path for an alternate Lean installation.

The script verifies the vendor file hashes, recompiles the seven Salt modules and `LogKernel.lean` in a new temporary directory, and runs `KernelAudit.lean`. The audit calls Lean's transitive axiom collector on both upstream engines, both specialized upstream block bounds, and both final kernel bounds. It fails if any dependency uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The build directory printed by the script contains the resulting modules for downstream imports.
