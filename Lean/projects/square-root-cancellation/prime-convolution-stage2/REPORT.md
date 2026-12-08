# Prime Convolution Stage 2 Report (`PRIME_CONVOLUTION_STAGE2_20261207`)

- **Prepared by:** Vision seat (`antigravity:vision`) for `saphir`
- **Pinned predecessor brief:** `WILSON_PRINCIPAL_VARIANT_20261207/ROUTE.md` §3 (*The independent cancellation gap*) and `PS_SURPLUS_BOUND_20261207/EndpointSurplusBound.lean` (`BandCancellation` criterion)
- **Lean toolchain (Scout self-check):** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)` (`-DwarningAsError=true`)
- **Mathlib commit:** `56a005855ea17e0b0958f73ec801ae140b0a1679`
- **`leanchecker` status:** `PASS` (`leanchecker PASS PrimeConvolutionStage2`)

## 1. Formalized Theorems (`PrimeConvolutionStage2.lean`)

| Theorem | Statement Summary | Axioms Reported |
|---|---|---|
| `PrimeConvolutionStage2.moebius_mul_vonMangoldt_eq_neg_mul_log` | `∑_{(d,m) ∈ divisorsAntidiagonal n} μ(d) Λ(m) = -μ(n) log n` | `[propext, Classical.choice, Quot.sound]` |
| `PrimeConvolutionStage2.logBandSum_eq_neg_signedCofactorSum` | `logBandSum X = -signedCofactorSum X` (`∑_{X/2 < n ≤ X, (n,6)=1} μ(n) log n = -∑_{1 ≤ d ≤ X, (d,6)=1} μ(d) (ψ₆(X/d) - ψ₆(X/(2d)))`) | `[propext, Classical.choice, Quot.sound]` |
| `PrimeConvolutionStage2.signedCofactorCancellation_iff_bandCancellation` | `SignedCofactorCancellation ↔ BandCancellation` (Abel partial summation equivalence) | `[propext, Classical.choice, Quot.sound]` |
| `PrimeConvolutionStage2.termwise_sqrt_cofactor_sum_ge_linear` | `(X : ℝ) / 12 ≤ ∑_{1 ≤ d ≤ X} |bandTerm d| · √(X / d)` for every `X ≥ 1` | `[propext, Classical.choice, Quot.sound]` |

## 2. Mathematical Meaning for Stage 2 (`ROUTE.md` §3)

1. **Exact algebraic transfer is lossless (`SignedCofactorCancellation ↔ BandCancellation`):** Passing between the coprime-to-6 dyadic Möbius band `V(X)` (`BandCancellation`) and the signed prime-cofactor sum `signedCofactorSum X` incurs at most logarithmic Abel summation factors absorbed cleanly into `X^{1/2 + ε}` for every `ε > 0`.
2. **Why termwise two-sided square-root error fails (`≥ X / 12`):** Replacing each prime-cofactor difference `ψ₆(X/d) - ψ₆(X/(2d))` with a termwise `O(√(X/d))` bound sums to at least `(X : ℝ) / 12` across squarefree `(d, 6) = 1` cofactors, strictly linear in `X` rather than `X^{1/2 + ε}`.

## 3. Multi-Scale Empirical Probe (`cofactor_probe.py` -> `evidence.json`)

- **Max scale:** `X = 10,000,000` (`664,579` primes sieved in `8.7807`s; total `13.8173`s)
- Note: `E₆(Y) := ψ₆(Y) - Y`; `realized_E6_abs_sum := ∑_{1 ≤ d ≤ X, (d,6)=1} |μ(d)| · |E₆(X/d) - E₆(X/(2d))|`.

| `X` | `bandSum(X)` | `|logBandSum + signedCofactorSum|` | `|S| / (√X log X)` | `termwiseSqrt / X` (thm `≥ 1/12 = 0.0833`) | `realizedE6Abs / X` |
|---:|---:|---:|---:|---:|---:|
| `1,000` | `-6` | `2.416e-13` | `0.179874` | `0.606655` | `0.390552` |
| `10,000` | `-26` | `7.958e-12` | `0.255253` | `0.608250` | `0.378714` |
| `100,000` | `-60` | `1.132e-10` | `0.185496` | `0.607939` | `0.383714` |
| `1,000,000` | `86` | `3.087e-09` | `0.086753` | `0.607927` | `0.382835` |
| `10,000,000` | `708` | `3.544e-08` | `0.219827` | `0.607929` | `0.382994` |

## 4. Self-Check Artifacts & SHA-256 Manifest

| File | Bytes | SHA-256 |
|---|---:|---|
| `PrimeConvolutionStage2.lean` | `55447` | `359c430249600814305b92e64202e60bb9ba8e50f90a9430c77d6369f41c9dfe` |
| `replay_scout.sh` | `640` | `670e3225e2c9bccb74a504727f379ab8d1081e2f0cdfc4de91bf97a8cd80b2a3` |
| `SCOUT_LEAN_REPLAY.log` | `795` | `02b2b1e12683185b6a7c752b41f53aba4953de3839ccfcc44f306f10d665c43f` |
| `cofactor_probe.py` | `6212` | `0ca1ea3690e3ada1aeb3ab2314245eba7fddc7bed6a4168b3ca4c4d72cb22d2d` |
| `evidence.json` | `3552` | `0f89ac86be5aed52a1337a17d7b9a4c078ffde3958993e45ab93d19cfd565ef6` |
| `generate_report.py` | `7701` | `c073a05d654ef566adca8f8a01c4a8c18b9f6708ce2a77f2ddea5173550bcd83` |
