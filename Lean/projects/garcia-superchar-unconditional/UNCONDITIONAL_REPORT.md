# Unconditional Supercharacter & García Pair-Balance Analysis (Zero RH/GRH/ERH Assumptions)

> Revised release report. Gemini’s original report has SHA-256 `9c73606775dcdbad6b009d9242347da7ef4e675ad037aa46ece5b08dcd9a75d9`. This revision clarifies the finite search and fixed-height certificate scope. The Lean source, Scout replay, certificate script, and certificate data retain their original bytes.

**Prepared in collaboration with:** `saphir`  
**Assumption policy:** Strictly unconditional (ZERO RH, GRH, ERH, or unproved zero-density hypotheses).  
**Scout verification:** `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`, `Mathlib 0df444a360eaa60ab8c11dca51a86af692955474`, `-DwarningAsError=true`, `leanchecker PASS`.  

## Summary First

Without assuming RH, GRH, or ERH, we establish four exact structural and computational results separating what is unconditionally proved from the true RH-equivalent barrier:

1. **Exact Ramanujan supercharacter & discrete-square identities (Lean-verified):** In [GarciaSupercharUnconditional.lean](GarciaSupercharUnconditional.lean), each off-diagonal reduced pair `(d*a, d*b)` carries `pairWeight (d*a, d*b) = 2 * μ(d)^2 * c_{ab}(1)` (`pairWeight_eq_ramanujan`), and the low-pair density coefficient `C(Y)` satisfies an exact finite discrete-square identity for every `Y ≥ 1` (`pairCoefficient_discrete_square_identity`).
2. **Exact sign flip of `H_Y(N)` unconditionally refutes `H_Y(N) ≤ 0` strategies (Lean + integer-interval witness):** Whenever `1/2 + C(Y)/ρ(6) < 0` at a fixed cutoff `Y`, `highPairs_eventually_positive_of_coeff_neg` proves unconditionally that there exist `c > 0` and `N₀` such that `H_Y(N) ≥ V(N)^2 + c * N` for all `N ≥ N₀`. Exact integer-scaled interval arithmetic (`10^-30` scaling, zero floats) certifies a positive sign at `Y = 64,462` and a negative sign at **`Y = 64,463`** (`[-0.0000803602436092859596, -0.0000803602436092859595]`), and certifies strict negativity at `Y = 65,000`, `70,000`, and `100,000`.
3. **No constant-height `C(Y)` bypass (`Y ≤ 2,000,000`):** Extending `C(Y)` to `Y = 2,000,000` shows that the apparent approach toward `-3/(2π^2) ≈ -0.151982` at `Y = 50,000` (`C(50,000) ≈ -0.143320`) overshoots past `-0.20` (`C(300,000) ≈ -0.201838`) before turning back up (`C(1,500,000) ≈ -0.184657`, `C(2,000,000) ≈ -0.187814`). As a purely analytic heuristic (not proved unconditionally), convergence of `C(Y)` to `-3/(2π^2)` requires cancellation sensitive to critical-line / off-line zeros of `ζ(s)`.
4. **Exact unconditional equivalence at the RH-band barrier (Lean-verified):** `cube_root_upper_bound_iff_band_bound` proves unconditionally (modulo the standard axioms `[propext, Classical.choice, Quot.sound]`) that the uniform one-sided high-pair bound `H_Y(N) + N C(Y) ≤ C_ε N^(1+ε)` at `Y = ⌊N^(1/3)⌋` (for all `ε > 0`) holds **if and only if** `|V(N)| ≤ K_ε N^(1/2+ε)` (square-root band Möbius cancellation for all `ε > 0`). Thus no unconditional manipulation of the independent high-pair identity alone can close the `1 + ε` bound without simultaneously proving `V(N) ≪_ε N^(1/2+ε)`.

---

## 1. Lean 4.33.1 Kernel-Verified Unconditional Theorems

- **Source:** `GarciaSupercharUnconditional.lean` (`39,423` B, SHA-256 `74cb09e64a4b1d3e58d693c93c5cc3debf9ad0d2978b3a2e1766b99468871978`)
- **Replay script:** `replay-scout.sh` (`854` B, SHA-256 `3905e90e156321080b5713be1e514cdbdaca2b7c1c1f8f702fc720b043b731d6`)
- **Scout verification log:** `SCOUT_UNCONDITIONAL_VERIFY.log` (`1,470` B, SHA-256 `479d6e498f970013e408c12fbfa907aebd74fbc0a2c5fc8100d3d759b8f3615f`)
- **Imports:** ONLY `GarciaBalance` (zero imports of `ExtendedRiemannHypothesis`, `PrincipalBand`, `ReciprocalGarciaBand`, `JoinedPrincipalGarcia`, or `Slot01_ERH_Atlas_Equiv`).

| Theorem | Mathematical Content | Axioms |
|---|---|---|
| `ramanujanSum_one` | `c_q(1) = μ(q)` | `[propext, Classical.choice, Quot.sound]` |
| `ramanujan_pair_factorization` | `μ(da) μ(db) = μ(d)^2 c_{ab}(1)` for `(a,b)=(d,a)=(d,b)=1` | `[propext, Classical.choice, Quot.sound]` |
| `pairWeight_eq_ramanujan` | `pairWeight (da, db) = 2 μ(d)^2 c_{ab}(1)` | `[propext, Classical.choice, Quot.sound]` |
| `density_six` | `density 6 = 3 / π^2` | `[propext, Classical.choice, Quot.sound]` |
| `bandDiagonal_asymptotic` | `|bandDiagonal N - N * (density 6 / 2)| ≤ 96 √N` (`N ≥ 2`) | `[propext, Classical.choice, Quot.sound]` |
| `pairCoefficient_discrete_square_identity` | `1/2 + C(Y)/ρ(6) = ∑_{(ℓ,6)=1, ℓ≤Y} (μ(ℓ)/ℓ) ∑_{k=1}^{2⌊Y/ℓ⌋-1} W_{ℓ,Y}(k)^2 / (k(k+1))` | `[propext, Classical.choice, Quot.sound]` |
| `highPairs_eventually_positive_of_coeff_neg` | `1/2 + C(Y)/ρ(6) < 0 ⇒ ∃ c > 0, N₀, ∀ N ≥ N₀, V(N)^2 + c N ≤ H_Y(N)` | `[propext, Classical.choice, Quot.sound]` |
| `residual_sharp_band_gap` | `|(H_Y(N) + N C(Y)) - (V(N)^2 - N ρ(6)/2)| ≤ 96 √N + |L_Y(N) - N C(Y)|` | `[propext, Classical.choice, Quot.sound]` |
| `cube_root_upper_bound_iff_band_bound` | Uniform `H_Y(N) + N C(Y) ≤ C_ε N^(1+ε)` at `Y = ⌊N^(1/3)⌋` iff `|V(N)| ≤ K_ε N^(1/2+ε)` for all `ε > 0` | `[propext, Classical.choice, Quot.sound]` |

<details><summary>Verbatim Scout verification log (`SCOUT_UNCONDITIONAL_VERIFY.log`)</summary>

```text
scout
Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474
74cb09e64a4b1d3e58d693c93c5cc3debf9ad0d2978b3a2e1766b99468871978  GarciaSupercharUnconditional.lean
'AtlasPairs.SupercharUnconditional.ramanujanSum_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtlasPairs.SupercharUnconditional.ramanujan_pair_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AtlasPairs.SupercharUnconditional.pairWeight_eq_ramanujan' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtlasPairs.SupercharUnconditional.density_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtlasPairs.SupercharUnconditional.bandDiagonal_asymptotic' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtlasPairs.SupercharUnconditional.pairCoefficient_discrete_square_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AtlasPairs.SupercharUnconditional.highPairs_eventually_positive_of_coeff_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AtlasPairs.SupercharUnconditional.residual_sharp_band_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'AtlasPairs.SupercharUnconditional.cube_root_upper_bound_iff_band_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Kernel compile PASS GarciaSupercharUnconditional
leanchecker PASS GarciaSupercharUnconditional
```

</details>

---

## 2. Exact Rational Cross-Checks & Integer-Interval Witness Certificates

### 2A. Exact `fractions.Fraction` Cross-Check (Zero Discrepancy)

Using `pairCoefficient_discrete_square_identity` vs. direct coprime-pair enumeration in exact rational arithmetic:

| `Y` | Exact Rational Value of `1/2 + C(Y)/ρ(6)` | Decimal (15 digits) | `|Direct - DiscreteSquare|` |
|---:|---|---:|---:|
| `1` | `1 / 2` | `0.500000000000000` | `0` |
| `5` | `1 / 2` | `0.500000000000000` | `0` |
| `10` | `9 / 16` | `0.562500000000000` | `0` |
| `25` | `2167 / 2520` | `0.859920634920635` | `0` |
| `50` | `140360833 / 126403200` | `1.110421516227437` | `0` |
| `100` | `141807151029163 / 114415639430400` | `1.239403561743196` | `0` |

### 2B. Rigorous Integer-Scaled Interval Arithmetic (`10^-30` Precision, Zero Floats)

An incremental sweep over `[45,000, 66,000]` (drift at `62,000` vs direct evaluation: `1.729e-14`; minimum in `[45,000, 62,000]` was `+0.004133469` at `Y = 55493`) located the adjacent opposite signs at `Y = 64,462` and `64,463` within that finite search. Pure integer-interval evaluation (no IEEE-754 floating-point arithmetic) certifies the following exact bounds for `1/2 + C(Y)/ρ(6)`:

| `Y` | Certified Lower Bound (`lo_dec22`) | Certified Upper Bound (`hi_dec22`) | Width | Sign Certificate |
|---:|---|---|---:|---|
| `100` | `+1.2394035617431958495265` | `+1.2394035617431958495266` | `2.46e-28` | Strictly `> 0` (`lo > 0`) |
| `50,000` | `+0.0284965933478124496492` | `+0.0284965933478124496493` | `1.25e-25` | Strictly `> 0` (`lo > 0`) |
| `64,000` | `+0.0160279575523100168605` | `+0.0160279575523100168606` | `1.60e-25` | Strictly `> 0` (`lo > 0`) |
| `64,462` | `+0.0005951651012383610633` | `+0.0005951651012383610634` | `1.61e-25` | Strictly `> 0` (`lo > 0`) |
| `64,463` | `-0.0000803602436092859596` | `-0.0000803602436092859595` | `1.61e-25` | **Strictly `< 0` (`hi < 0`)** |
| `65,000` | `-0.0101219449925636073407` | `-0.0101219449925636073406` | `1.62e-25` | **Strictly `< 0` (`hi < 0`)** |
| `70,000` | `-0.0307799444221954608999` | `-0.0307799444221954608998` | `1.75e-25` | **Strictly `< 0` (`hi < 0`)** |
| `100,000` | `-0.0342067609367991096664` | `-0.0342067609367991096663` | `2.50e-25` | **Strictly `< 0` (`hi < 0`)** |

By Lean theorem `highPairs_eventually_positive_of_coeff_neg`, each certified `< 0` witness (`Y = 64,463`, `65,000`, `70,000`, `100,000`) **unconditionally proves** `H_Y(N) ≥ V(N)^2 + c N` for sufficiently large `N`. Each certified negative height gives a counterexample to a proposed universal nonpositive sign for raw `H_Y(N)`. The certificates cover the listed fixed heights.

---

## 3. Extended Floating-Point Profile (`Y ≤ 2,000,000`)

Double-precision diagnostic evaluations (`ρ(6) = 3/π^2 ≈ 0.303963550927`, `-ρ(6)/2 = -3/(2π^2) ≈ -0.151981775464`):

| `Y` | `1/2 + C(Y)/ρ(6)` | `C(Y)` | `C(Y) + 3/(2π^2)` | `ℓ = 1` | `ℓ = 5` | `ℓ = 7` | `ℓ = 35` |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `10` | `+0.562500` | `+0.018998` | `+0.170979` | `+0.6866` | `-0.0694` | `-0.0547` | `+0.0000` |
| `50` | `+1.110422` | `+0.185546` | `+0.337528` | `+1.4604` | `-0.0770` | `-0.0623` | `+0.0076` |
| `100` | `+1.239404` | `+0.224752` | `+0.376734` | `+1.7296` | `-0.1261` | `-0.0759` | `+0.0076` |
| `1,000` | `+1.219452` | `+0.218687` | `+0.370669` | `+2.6117` | `-0.3805` | `-0.2372` | `+0.0136` |
| `10,000` | `+0.522859` | `+0.006948` | `+0.158930` | `+3.0621` | `-0.6154` | `-0.4037` | `+0.0546` |
| `50,000` | `+0.028497` | `-0.143320` | `+0.008662` | `+3.1571` | `-0.7324` | `-0.4958` | `+0.0900` |
| `60,000` | `+0.062816` | `-0.132888` | `+0.019094` | `+3.2061` | `-0.7350` | `-0.4954` | `+0.0960` |
| `64,000` | `+0.016028` | `-0.147110` | `+0.004872` | `+3.1841` | `-0.7407` | `-0.5008` | `+0.0970` |
| `64,462` | `+0.000595` | `-0.151801` | `+0.000181` | `+3.1768` | `-0.7394` | `-0.5020` | `+0.0968` |
| `64,463` | `-0.000080` | `-0.152006` | `-0.000024` | `+3.1766` | `-0.7394` | `-0.5024` | `+0.0968` |
| `65,000` | `-0.010122` | `-0.155058` | `-0.003077` | `+3.1741` | `-0.7422` | `-0.5032` | `+0.0966` |
| `68,000` | `-0.000022` | `-0.151989` | `-0.000007` | `+3.1838` | `-0.7430` | `-0.5046` | `+0.0979` |
| `70,000` | `-0.030780` | `-0.161338` | `-0.009356` | `+3.1757` | `-0.7465` | `-0.5072` | `+0.0984` |
| `75,000` | `-0.027344` | `-0.160293` | `-0.008312` | `+3.1816` | `-0.7456` | `-0.5098` | `+0.1006` |
| `100,000` | `-0.034207` | `-0.162379` | `-0.010398` | `+3.2069` | `-0.7553` | `-0.5132` | `+0.1077` |
| `200,000` | `-0.124797` | `-0.189916` | `-0.037934` | `+3.2204` | `-0.7830` | `-0.5347` | `+0.1194` |
| `300,000` | `-0.164020` | `-0.201838` | `-0.049856` | `+3.2410` | `-0.8002` | `-0.5505` | `+0.1252` |
| `500,000` | `-0.152309` | `-0.198278` | `-0.046296` | `+3.2466` | `-0.8063` | `-0.5534` | `+0.1331` |
| `750,000` | `-0.154634` | `-0.198985` | `-0.047003` | `+3.2538` | `-0.8130` | `-0.5609` | `+0.1386` |
| `1,000,000` | `-0.141750` | `-0.195069` | `-0.043087` | `+3.2619` | `-0.8164` | `-0.5645` | `+0.1422` |
| `1,500,000` | `-0.107497` | `-0.184657` | `-0.032675` | `+3.2772` | `-0.8193` | `-0.5671` | `+0.1477` |
| `2,000,000` | `-0.117884` | `-0.187814` | `-0.035833` | `+3.2733` | `-0.8264` | `-0.5702` | `+0.1497` |

The `ℓ = 1` diagonal-free square contribution grows steadily (`+0.6866` at `Y=10` to `+3.2733` at `Y=2,000,000`), while `ℓ > 1` alternating terms give negative values of `1/2 + C(Y)/ρ(6)` at several sampled heights starting at `Y = 64,463`, reaching `-0.164020` (`C(Y) = -0.201838`) at `Y = 300,000` before rebounding to `-0.107497` (`C(Y) = -0.184657`) at `Y = 1,500,000`.

---

## 4. Honest Boundary: Why Unconditional Methods Stop Here

Three distinct barriers prevent closing the independent supercharacter path unconditionally at `Y = ⌊N^(1/3)⌋`:

1. **The cube-root equivalence barrier (Lean-proved):** `cube_root_upper_bound_iff_band_bound` proves unconditionally that the target bound `H_Y(N) + N C(Y) ≤ C_ε N^(1+ε)` at `Y = ⌊N^(1/3)⌋` is logically equivalent to `|V(N)| ≤ K_ε N^(1/2+ε)`. Even with a one-sided (`≤`) inequality rather than `|·|`, `bandDiagonal N ≥ 0` and `bandSum N ^ 2 ≥ 0` force `V(N)^2` itself below `(C + 1 + A_ε) N^(1+2ε)`, recovering full two-sided square-root band cancellation.
2. **Why raising the sieve threshold `Y = X^α` past `α = 1/3` does not bypass RH:** The cube-root threshold `Y = X^(1/3)` in `PairHeight.lean` arises from the `O(√t)` pointwise error in `CoprimeSquarefree.lean` (`√X · Y^(3/2) ≤ X` at `Y = X^(1/3)`). Even if an unconditional exponential-sum or bilinear-averaging theorem improves `|L_Y(X) - X C(Y)| ≤ X^(1+ε)` to some `α ∈ (1/3, 1/2)`, replacing `Y = X^(1/3)` with `Y = X^α` only changes which `H_Y(X)` is left over; the identity `V(X)^2 = Q(X) + L_Y(X) + H_Y(X)` still locks `H_Y(X) + X C(Y)` to `V(X)^2 - X ρ(6)/2` (up to the `O(√X)` diagonal error and `|L_Y(X) - X C(Y)|`).
3. **Analytic heuristic on `C(Y)` as `Y → ∞` (NOT an unconditional theorem):** Treating the Mellin transform of `coprimeWeight(n)` formally, the generating Dirichlet series is `D(s) = ∏_{p ≥ 5} (1 - (p/(p+1)) p^(-s))`, whose Euler product factors over `1/ζ(s)` with local convergent factors. Over any hypothetical off-line zero `ρ = β + iγ` (`β > 1/2`), the truncated cross-ratio Euler product converges to a finite nonzero limit (whereas at `β = 1/2` it tends toward `0`):

| `β` (with `γ = 14.134725`, `5 ≤ p ≤ 9973`) | Partial Euler Product |
|---:|---:|
| `0.50` | `0.254028` |
| `0.60` | `0.558892` |
| `0.75` | `0.806937` |
| `0.90` | `0.907016` |

**Source data:** [certify_results.json](certify_results.json) (`14,924` B, SHA-256 `e81d76bc020025b67c9bd31055fc428f591a68f106fb4fd460568183ab7f54d9`).
