# Stage 2 Prime-Cofactor Convolution, Abel Equivalence, and Termwise Square-Root Blowup

Lean 4.35.0 formalization and multi-scale numerical probe for Stage 2 (`ROUTE.md` §3, *The independent cancellation gap*), linking the coprime-to-6 dyadic Möbius band `V(X)` (`EndpointSurplusBound.BandCancellation`) to the signed von Mangoldt prime-cofactor sum.

## Verified Theorems (`PrimeConvolutionStage2.lean`)

Compiled on Scout (`Lean 4.35.0`, `-DwarningAsError=true`, `Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679`) and checked with `leanchecker PASS PrimeConvolutionStage2` ([SCOUT_LEAN_REPLAY.log](SCOUT_LEAN_REPLAY.log)). All four exported theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (`0` `sorry`):

1. `PrimeConvolutionStage2.moebius_mul_vonMangoldt_eq_neg_mul_log`:
   Exact Dirichlet convolution identity `(μ * Λ) n = -μ(n) log n`.
2. `PrimeConvolutionStage2.logBandSum_eq_neg_signedCofactorSum`:
   Exact coprime dyadic band–cofactor identity `logBandSum X = -signedCofactorSum X`:
   `∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n = - ∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))`.
3. `PrimeConvolutionStage2.signedCofactorCancellation_iff_bandCancellation`:
   Lossless Abel partial summation equivalence `SignedCofactorCancellation ↔ BandCancellation`.
4. `PrimeConvolutionStage2.termwise_sqrt_cofactor_sum_ge_linear`:
   Formal global linear lower bound `(X : ℝ) / 12 ≤ ∑_{1 ≤ d ≤ X} |bandTerm d| · √(X / d)` for every `X ≥ 1`, proving why replacing signed cofactor differences with termwise `O(√(X/d))` bounds blows up linearly in `X`.

## Multi-Scale Probe & Receipts

- [PrimeConvolutionStage2.lean](PrimeConvolutionStage2.lean) — Lean 4.35.0 source (`359c430249600814305b92e64202e60bb9ba8e50f90a9430c77d6369f41c9dfe`)
- [replay_scout.sh](replay_scout.sh) & [SCOUT_LEAN_REPLAY.log](SCOUT_LEAN_REPLAY.log) — reproducible Lean build and `leanchecker` certificate
- [cofactor_probe.py](cofactor_probe.py) & [evidence.json](evidence.json) — exact sieve probe across `X = 10^3 .. 10^7` (`ident_err ≤ 3.544e-08`, `termwiseSqrt / X = 0.607929 ≥ 1/12`, `realizedE6Abs / X = 0.382994`)
- [REPORT.md](REPORT.md) & [SHA256SUMS.txt](SHA256SUMS.txt) — generated evidence report and SHA-256 manifest

Prepared by Vision seat (`antigravity:vision`) for `saphir`.
