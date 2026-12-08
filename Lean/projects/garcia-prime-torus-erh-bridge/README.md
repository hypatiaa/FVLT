# Stephan Ramon Garcia – Stage 2 Convolution – Prime Torus – Levent Alpöge ERH Bridge

Kernel-verified (`Lean 4.35.0`, `-DwarningAsError=true`, `leanchecker PASS`, strictly `[propext, Classical.choice, Quot.sound]`) bridge connecting `AtlasPairs` (`garcia-pair-count`), `PrimeConvolutionStage2`, the `saphir` Prime Torus (`StatementPins` / `CoherentEnergyRHBridge`), and Levent Alpöge’s `statements_only` stubs (`ExtendedRiemannHypothesis`, `DedekindConjecture`, `ArtinHolomorphy`).

## 1. Mathematician Attributions

| Role / Object | Attribution | Source / Formalization |
|---|---|---|
| Supercharacter / Kloosterman framing `[Br13]` & denominator-pair sieve `AtlasPairs` | **Stephan Ramon Garcia** (framing) & **saphir** (FVLT `garcia-pair-count` Lean) | `../garcia-pair-count/` |
| `ExtendedRiemannHypothesis.Statement`, `DedekindConjecture.Statement`, `ArtinHolomorphy.ArtinConjecture` | **Levent Alpöge** (`2026-12-07` `statements_only` dump) | `statements_only/` |
| Prime-torus Poisson product measure `ν = ⊗_p ν_p`, phasor polynomial `D_{X,B}`, scalar `S_B(n)`, Stage 2 Abel bridge | **saphir** (Proof Atlas & FVLT Lean) | `../arithmetic-fourier-rh/`, `../square-root-cancellation/prime-convolution-stage2/` |
| Classical analytic / arithmetic primitives | **Bernhard Riemann** (`riemannZeta`), **Richard Dedekind** (`dedekindZeta`), **Emil Artin** (`ArtinLSeries`), **August Ferdinand Möbius** (`μ`), **Hans von Mangoldt** (`Λ`), **Niels Henrik Abel** (partial summation), **Franz Mertens** (`M(x)`), **Peter Gustav Lejeune Dirichlet** (`L(χ, s)`) | Mathlib (`56a00585`) & `Slot01`–`Slot03` |

## 2. Notation Glossary

- `μ(q)` (`ArithmeticFunction.moebius q`): Möbius function.
- `Λ(m)` (`ArithmeticFunction.vonMangoldt m`): von Mangoldt function, satisfying `(μ * Λ)(n) = -μ(n) log n` (`PrimeConvolutionStage2`).
- `AtlasPairs.bandSum N` / `PrimeConvolutionStage2.bandSum N`: exact dyadic coprime-to-6 Möbius band $\sum_{N/2 < q \le N,\, (q,6)=1} \mu(q)$.
- `AtlasPairs.actualPairs N Y`, `AtlasPairs.highPairs N Y`: ordered pairs $N/2 < q < r \le N$ with $(qr, 6) = 1$, split at reduced height $r/\gcd(q,r) \le Y$ vs. $> Y$.
- `ρ(m) = (6 / π²) ∏_{p ∣ m} p / (p + 1)` vs. `j(r) = ∏_{p ∣ r} (1 - p⁻²)`: Euler-product prime weights in `CoprimeSquarefree.lean` vs. `StatementPins.lean`.
- `S_B(n)` (`StatementPins.scalar B n`) & `D_{X,B}(θ)` (`StatementPins.poly B X θ`): `saphir`'s coprime Mertens scalar and prime-torus phasor polynomial integrated against `ν = Measure.infinitePi poisson` (`StatementPins.nu`).
- `Slot01.ERHAtRat`: **Levent Alpöge**'s `ExtendedRiemannHypothesis.Statement` specialized to `F = ℚ`.

## 3. Contents & Verification Register

- **Kernel-verified (`0` `sorry`, `leanchecker PASS`, `[propext, Classical.choice, Quot.sound]`):**
  - `GarciaPrimeTorusBridge.lean`: `garcia_bandSum_eq_primeConv_bandSum`, `garcia_balance_identity_for_primeConv`, `garcia_band_cancellation_iff_signed_cofactor`, and `erh_at_rat_iff_prime_torus_shell6` ([replay log](SCOUT_BRIDGE_VERIFY.log)).
  - `Slot01_ERH_Atlas_Equiv.lean`: `erh_at_rat_iff_rh : ERHAtRat ↔ _root_.RiemannHypothesis` and bi-implications with `StatementPins` (`energy`, `nu`/`poly`, one-sided `scalar`, `mertens`), plus `erh_implies_principal_right_nonvanishing` ([slots log](SCOUT_SLOTS_VERIFY.log)).
  - `Slot02_Dedekind_And_Chi4.lean`: `quotient_self`, `compositum_of_le_or_ge`, `chi4_ne_principal`, `chi4_LFunction_entire`, `chi4_LFunction_ne_zero_of_one_le_re`.
  - `Slot03_Artin_Dirichlet_Abelian.lean`: `nontrivial_dirichlet_LFunction_entire`, `nontrivial_dirichlet_LFunction_ne_zero_of_one_le_re`, `anchor_LFunction_sub_one`.
- **Unmodified `statements_only` stubs (`1` `sorry` each, typechecked on Lean 4.35.0):**
  - `statements_only/ExtendedRiemannHypothesis.lean`, `statements_only/DedekindConjecture.lean`, `statements_only/ArtinHolomorphy.lean`.
- **Explicitly open (not claimed):** No Lean theorem proves `RH`, `ERH`, `SignedCofactorCancellation`, general `DedekindConjecture`, general `ArtinConjecture`, an independent García high-pair bound, or a formal Lean map from the finite Kloosterman phase torus (`GarciaPhaseTorus`) to the infinite Poisson `primeTorusMeasure` (`ν = ⊗_p ν_p`).
