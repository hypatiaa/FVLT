# Vernier Coupling & Quotient Walk Report (`cOpen` / `qNet` / `E_X(z)`)

- **Coordinator / Request:** `saphir` (public handle) — Parts 1 & 2 along the unconditional Vernier / independent cancellation route.
- **RH / GRH / ERH Assumptions:** **None** (zero unproved analytic hypotheses assumed anywhere in the Lean formalization or finite probes).
- **Toolchain Pinned (`scout`):** `Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (`-DwarningAsError=true`, `leanchecker --verbose`).
- **Scout Verification Verdict:** `PASS Vernier coupling bridge source, axioms, and kernel replay` (`total #print axioms theorems`: `41`, `VernierCoupling theorems`: `14`, `sorryAx present`: `False`).

> [!NOTE]
> **Epistemic Separation:** Results below strictly distinguish **(1) Lean 4.35 kernel-checked theorems**, **(2) `sage-nucleus` exact `QQ` matrix evaluations**, **(3) finite Python evaluations (`vernier_quotient_probe.json`)**, and **(4) open analytic asymptotics** (`U(x) = O_ε(x^(1/2+ε))`, mean-block gap, and `W_half(B)` growth). None of (2)–(3) proves a general theorem beyond its tested finite domain.

---

## 1. Part 1 (`cOpen`): Lean 4.35 Formalization (`VernierCouplingBridge.lean`)

The unformalized analytic-combinatorial proofs noted in `evidence/vernier-coupling/REPORT.md` have been formalized in `VernierCouplingBridge.lean` and kernel-replayed on `scout` with `CrystalBridge.lean`, `ThreeToothVernierBridge.lean`, and `VernierPairingDirac.lean`:

1. **Left-Flank Farey Minor & Vernier Binomial Kernel (`Ratioque.VernierCoupling`):** `vernier_leftFlank_det` and `vernier_leftFlank_abs_det` establish $|\det| = 1$ via unit-step Pascal recurrence; `vernierKernel H i j = choose (2*H) (H + j - i)` (`|j - i| ≤ H`, else `0`).
2. **Monotone Uncrossing, Chronological Greedy & Hall Eq. (65):** `exists_monotone_of_radiusMatching`, constructive Hall witness theorem `exists_hall_witness`, and `unmatched_eq_abs_diff_add_two_max_deficiency` proving $U = |P - N| + 2 \max_{S \subseteq T}(|S| - |N_H(S)|)$.
3. **Self-Contained Rectangular Cauchy-Binet & Total Positivity:** `det_mul_eq_sum_orderEmb`, `stepMat_pow_minor_pos_iff`, and `vernierKernel_minor_pos_iff` prove every square minor of `vernierKernel H` on strictly increasing index sets has nonnegative determinant, strictly positive iff $|p_t - n_t| \le H$ for all $t$.
4. **Exact Binomial Rank = Max Matching = Dirac Nullity:** `vernierIdxMatrix_rank_eq_maxRadiusMatching`, odd-index equal-rank transfer `vernierBandMatrix_rank_eq_maxRadiusMatching`, and `diracKer_vernierBand_eq_unmatched`.
5. **Offset-Averaged Short-Interval Inequality & Conditional RH:** `unmatched_le_offset_average` (`REPORT.md` Eq. 59) proves $U_f(x) \le 2h + h^{-1}\sum_{t=\lfloor x/2\rfloor}^{\lfloor x\rfloor - h} |S_f(t,h)|$, wired via `riemannHypothesis_of_vernier_surplus_bound` and `riemannHypothesis_of_vernier_short_interval_average`.

### Kernel-Checked `VernierCouplingBridge` Theorems & Axiom Lists (from `SCOUT_VERNIER_COUPLING_VERIFY.log`)

| Theorem | Axioms (`#print axioms`) |
|---|---|
| `Ratioque.VernierCoupling.vernier_leftFlank_det` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.vernier_leftFlank_abs_det` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.exists_monotone_of_radiusMatching` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.exists_hall_witness` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.unmatched_eq_abs_diff_add_two_max_deficiency` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.det_mul_eq_sum_orderEmb` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.stepMat_pow_minor_pos_iff` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.vernierKernel_minor_pos_iff` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.vernierIdxMatrix_rank_eq_maxRadiusMatching` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.vernierBandMatrix_rank_eq_maxRadiusMatching` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.diracKer_vernierBand_eq_unmatched` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.unmatched_le_offset_average` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.riemannHypothesis_of_vernier_surplus_bound` | `[propext, Classical.choice, Quot.sound]` |
| `Ratioque.VernierCoupling.riemannHypothesis_of_vernier_short_interval_average` | `[propext, Classical.choice, Quot.sound]` |

---

## 2. Part 2A: Independent `sage-nucleus` Exact `QQ` Checks

Evaluated independently over exact rationals (`QQ`) in SageMath `10.9` (`sage-nucleus`, host `nucleus`):
- `stepMat_pow_minor_pos_iff` check (`N=10`, `t ∈ {1..4}`, `k ∈ {1..3}`): **`121,484` minors checked, `0` mismatches**.
- `vernierKernel_minor_pos_iff` check (`H ∈ {1..3}`, pool `{0..7}`, `k ∈ {1..3}`): **`11,952` minors checked, `0` mismatches**.
- `vernierBandMatrix_rank_eq_maxRadiusMatching` exact `QQ` rank vs. greedy `maxRadiusMatching`: **`32/32` checks matched** across `x ∈ {40, 115, 200, 300}`, both untwisted `mu` and `mu * chi4`, and `H ∈ {2, 5, isqrt(x), floor(x^(2/3))}`.

---

## 3. Part 2B: `cOpen` Global Matching vs. Offset-Averaged Barrier (`X <= 2,000,000`)

| `X` | Twist | `h = floor(sqrt X)` | `V(X)` | `U(X,h)` | `Delta_Hall` | `B_avg(X,h)` | `U / sqrt(X)` | `B_avg / X^(2/3)` | Gap `B_avg / U` |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 115 | `untwisted` | 10 | -8 | 8 | 0 | 27.80 | 0.746 | 1.176 | 3.48x |
| 115 | `chi4` | 10 | 0 | 2 | 1 | 29.00 | 0.187 | 1.226 | 14.50x |
| 720 | `untwisted` | 26 | -11 | 11 | 0 | 76.00 | 0.410 | 0.946 | 6.91x |
| 720 | `chi4` | 26 | 3 | 3 | 0 | 84.15 | 0.112 | 1.048 | 28.05x |
| 1,417 | `untwisted` | 37 | -1 | 3 | 1 | 125.00 | 0.080 | 0.991 | 41.67x |
| 1,417 | `chi4` | 37 | -9 | 9 | 0 | 121.54 | 0.239 | 0.963 | 13.50x |
| 10,000 | `untwisted` | 100 | -26 | 26 | 0 | 426.02 | 0.260 | 0.918 | 16.39x |
| 10,000 | `chi4` | 100 | -10 | 10 | 0 | 402.36 | 0.100 | 0.867 | 40.24x |
| 100,000 | `untwisted` | 316 | -60 | 60 | 0 | 1,808.63 | 0.190 | 0.839 | 30.14x |
| 100,000 | `chi4` | 316 | -60 | 60 | 0 | 1,854.65 | 0.190 | 0.861 | 30.91x |
| 500,000 | `untwisted` | 707 | 17 | 17 | 0 | 5,503.60 | 0.024 | 0.874 | 323.74x |
| 500,000 | `chi4` | 707 | 43 | 43 | 0 | 5,598.76 | 0.061 | 0.889 | 130.20x |
| 1,000,000 | `untwisted` | 1,000 | 86 | 86 | 0 | 8,845.88 | 0.086 | 0.885 | 102.86x |
| 1,000,000 | `chi4` | 1,000 | 222 | 494 | 136 | 8,883.42 | 0.494 | 0.888 | 17.98x |
| 2,000,000 | `untwisted` | 1,414 | -132 | 132 | 0 | 14,544.70 | 0.093 | 0.916 | 110.19x |
| 2,000,000 | `chi4` | 1,414 | -306 | 306 | 0 | 14,376.52 | 0.216 | 0.906 | 46.98x |

At $h = \lfloor X^{2/3}\rfloor$ (`twothirds`), `B_avg` scales linearly in $2h \approx 2 X^{2/3}$ (`~2.10–2.25 X^(2/3)` across $X \le 2{\cdot}10^6$), whereas at $h = \lfloor \sqrt{X}\rfloor$ (`sqrt`) the block-variation term $h^{-1}\sum |S_f(t,h)|$ drives `B_avg / X^(2/3)` around `0.84–0.95` while exact matching deficit `U` remains bounded inside `0.024–0.746 sqrt(X)` (`Delta_Hall = 0` on 7/8 untwisted `sqrt` samples; `Delta_Hall = 1` at `X = 1,417`). By contrast, for `chi4` at `h = sqrt(X)`, finite local Hall bottlenecks appear (e.g. `Delta_Hall = 136`, witness span `[500003, 629659]`, `U = 494` vs `|V| = 222` at `X = 1,000,000`), which vanish completely when widening to `h = floor(X^(2/3))` (`Delta_Hall = 0`, `U = 222`).

---

## 4. Part 2C: `qNet` (`QuotientHalf.halfWalk`) & Joint Shells (`X = B^2`)

### `QuotientHalf.halfWalk(B)` Decomposition (`B <= 2,000`)

| `B` | `B^2` | `W_half(B)` | `W_half / B` | `5p` family | `35p` family | `35p / 5p` |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 100 | -4 | -0.4000 | 0 | 0 | n/a |
| 20 | 400 | -6 | -0.3000 | -6 | 0 | -0.000000 |
| 50 | 2,500 | -13 | -0.2600 | -80 | 18 | -0.225000 |
| 100 | 10,000 | -26 | -0.2600 | -610 | 126 | -0.206557 |
| 200 | 40,000 | -36 | -0.1800 | -3,168 | 718 | -0.226641 |
| 500 | 250,000 | -68 | -0.1360 | -25,798 | 6,246 | -0.242112 |
| 1,000 | 1,000,000 | 86 | 0.0860 | -119,658 | 30,154 | -0.252002 |
| 1,500 | 2,250,000 | -155 | -0.1033 | -287,400 | 74,536 | -0.259346 |
| 2,000 | 4,000,000 | 82 | 0.0410 | -533,040 | 140,162 | -0.262948 |

At `B = 2,000`, individual `omega(ab)` layers carry alternating mass up to `10^6` (`omega=0`: `-666,666`, `omega=1`: `+1,884,748`, `omega=2`: `-1,904,199`, `omega=3`: `+818,007`, `omega=4`: `-138,106`, `omega=5`: `+6,324`, `omega=6`: `-26`), cancelling to `W_half(2000) = 82` (`0.0410 * B`).

### Joint Shells `X = B^2`: `cOpen`, `W_half(B)`, and `z`-Rough Sieve Waterfall `E_X(z)`

| `B` | `X = B^2` | `V(X)` | `U(X, B)` | `Delta_Hall` | `B_avg(X, B)` | `W_half(B)` | `E_X(floor(X^(1/3)))` | `E_X(B) = -(pi(X)-pi(X/2))` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20 | 400 | -6 | 6 | 0 | 55.80 | -6 | -22 | -32 |
| 50 | 2,500 | -13 | 13 | 0 | 179.12 | -13 | -91 | -163 |
| 100 | 10,000 | -26 | 26 | 0 | 426.02 | -26 | -266 | -560 |
| 200 | 40,000 | -36 | 36 | 0 | 1,032.02 | -36 | -824 | -1,941 |
| 500 | 250,000 | -68 | 68 | 0 | 3,467.43 | -68 | -4,099 | -10,310 |
| 1,000 | 1,000,000 | 86 | 86 | 0 | 8,845.88 | 86 | -13,474 | -36,960 |

**Exact Joint Observation:** Across all six shells $B \in \{20, 50, 100, 200, 500, 1000\}$, `QuotientHalf.halfWalk(B)` equals `V(B^2)` to the exact integer (`W_half(B) = V(B^2)`), because for $\gcd(q,6)=1$ and $B < q \le B^2$, the truncated Dirichlet square $\sum_{ab|q,\, a\le B,\, b\le B} c(a)c(b)$ equals $-c(q) = -\mu(q)$ identically (both tail sums $a > B$ and $b > B$ automatically force the co-factor $\le B$ and are disjoint for $q \le B^2$). Consequently, passing through $E_X(B)$ isolates the large prime excess $-( \pi(X) - \pi(X/2) )$, whereas cancelling `W_half(B)` directly against $V(B^2)$ is an exact algebraic reformulation of the same global active-band imbalance whose matching-surplus bridge `U(X) >= |V(X)|` is proved unconditionally in `VernierCouplingBridge.lean`.

---

## 5. Verified Artifact Inventory & SHA-256 Digests

| File | Bytes | SHA-256 |
|---|---:|---|
| `CrystalBridge.lean` | 44,256 | `09be0284432a0026e184cd57349f8f1f17ba761d9485e095269f40bc7313d6ab` |
| `ThreeToothVernierBridge.lean` | 22,895 | `657af6f83d71ea87d615f3e919a386a3111f066ba6f74c78b36edeac06ec3382` |
| `VernierPairingDirac.lean` | 34,666 | `59c9016bd89f1e86cfd6a43f93eb76d109ad2b2d24e5dcbe84e34a37ff61221a` |
| `VernierCouplingBridge.lean` | 102,599 | `cbd41c49e74701eeef16d6686ed78e849257ad982e15ee7b0026e21012175b0e` |
| `replay-scout.sh` | 1,132 | `776f439b80a0e6620b8014e404aad252f90ff947ebca2c54586f85f22e2d28cf` |
| `SCOUT_VERNIER_COUPLING_VERIFY.log` | 5,945 | `315777ede42fb6807dcaeccfab3ab356c71040c9c36e7f521a49935225efd331` |
| `probe_vernier_and_quotient.py` | 18,256 | `dd1809cb577d6ed3df733e5cc1a986df73cec153837b1729b7c8f967c07ef021` |
| `vernier_quotient_probe.json` | 40,242 | `64d078170b8d8ce578b85eac23be0052dc9563a40c949a6240c45969bae75275` |
| `build_vernier_report.py` | 12,708 | `f58e38ae958ef668a34a6ef13b99e0146e884f0ab84a695f182a80b675defd76` |

*(The digest for `VERNIER_COUPLING_AND_QUOTIENT_REPORT.md` itself is recorded in `SHA256SUMS.txt` after generation.)*
