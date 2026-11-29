import Ruliology.CellularAutomata.Rule30Prize
import Ruliology.CellularAutomata.Rule30Jen
import Ruliology.CellularAutomata.Rule30Realization
import Ruliology.CellularAutomata.Rule30FiniteConfigs
import Ruliology.CellularAutomata.Rule30Coupled
import FVLTConductorProjectorsV1
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq

namespace Ruliology.CellularAutomata.FVLTRule30WindowBridgeV1

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30Coupled
open FVLTPeriodProjectorsV1 FVLTConductorProjectorsV1
open scoped BigOperators ArithmeticFunction.Moebius

/-!
# FVLT-H1 Milestone C: Rule 30 Column-Window Bridge and T9 Initial-Cone Exact-Conductor Profile

This module discharges **Milestone C** of Work Order `FVLT-H1`
(`FVLT_H1_GEMINI_WORK_ORDER_v0_1_20261028.md`, Stack Bus `#908` / `#909`),
governed by the FVLT v3.3.0 kernel (`kernel_v3_3_0.md`,
SHA-256 `35ca26ee4cc68fee56013a769070eb14240ddf8aa8376b038a29c3d470e2b5ce`)
and `T9_INITIAL_CONE_v0_1_20261028/REPORT_ROOT.md`
(SHA-256 `9a715890f2eb3286fad742fe26cd4c5f1cb5354882f7444747f2df4b8642e06b`):

1. **Window Congruence & Mean-Scale Energy (`§1`):**
   * Proves that `Q N m`, `P N q`, `sumInner N`, `F_fold N m`, and `E_full N q` depend only on the
     finite window samples `0 ≤ t < N` (`Q_congr_on_range`, `P_congr_on_range`,
     `E_full_congr_on_range`), so finite-window projections require no assumption that the
     infinite trace is periodic.
   * Defines the mean-scale exact-conductor energy `E_mean N q x = (N : K)⁻¹ * E_full N q x` and
     proves `sum_E_mean_eq_mean_norm_sq`.

2. **Actual Rule 30 Column-Window Signals (`§2`):**
   * Defines both spin conventions (`spinPM : true ↦ 1, false ↦ -1`, matching T9 `2C - 1`, and
     `spinWalsh : true ↦ -1, false ↦ 1`, matching `Rule30HelixBridgeV1`) and proves their exact
     negation/norm relations (`spinPM_eq_neg_spinWalsh`, `spinPM_sq`, `spinWalsh_sq`).
   * Defines finite column-window signals of positive length `N` starting at `t0` for:
     - the canonical kit seed `cell` (`cellWindowSignal`),
     - general full-line Rule 30 evolution `evol` (`evolWindowSignal`),
     - the inductive driven left column `drivenLeftCol c r d` (`drivenLeftWindowSignal`),
       together with the exact bridge `evol_neg_eq_drivenLeftCol` (`evol y t (-d) = drivenLeftCol c r d t`).
   * Instantiates the complete-residue exact-conductor decomposition
     `∑_{q ∈ N.divisors} P_q x(t) = x(t)` (`0 ≤ t < N`), sum-scale Parseval
     `∑_{q ∈ N.divisors} E_full N q x = N`, and mean-scale Parseval
     `∑_{q ∈ N.divisors} E_mean N q x = 1` on actual Rule 30 column windows without assuming
     infinite periodicity.

3. **Constant & Kronecker Delta Signals and Ramanujan Sums (`§3`):**
   * Proves `Q_constSignal`, `P_constSignal`, `Q_deltaMod`, and `P_deltaMod`.
   * Defines the classical Ramanujan sum `ramanujanSumZ q n = ∑_{m ∈ q.divisors, m ∣ n} μ(q/m) m`
     for `n : Int` alongside `ramanujanSum q t a`, proves `ramanujanSum_eq_ramanujanSumZ`
     (`ramanujanSum q t a = ramanujanSumZ q ((t : Int) - (a : Int))`), and proves
     `ramanujanSum_diag_eq_totient` (`c_q(0) = φ(q)` via `Nat.sum_totient` and Milestone B's
     divisor Möbius uniqueness).

4. **T9 Initial-Cone Prefix `x = -1 + 2 δ_a` (`§4`):**
   * Formalizes `conePrefix N a` (`x(t) = -1 + 2 δ_{a mod N}(t)`) for arbitrary `0 < N` and phase
     `a : Nat`, as well as `conePrefixT9 s = conePrefix (s + 1) s` (`N = s + 1, a = N - 1`), and
     bridges any driven left column satisfying the T9 initial-cone condition at depth `d` on
     `0 ≤ t ≤ s` directly to `conePrefixT9 s` (`drivenLeftWindowSignal_eq_conePrefixT9_on_range`).
   * Proves all five Milestone C target identities:
     - `P_one_conePrefix`: `P N 1 (conePrefix N a) t = (2 - (N : K)) / (N : K)`
     - `P_conePrefix_of_gt_one`: for `q ∣ N, 1 < q`,
       `P N q (conePrefix N a) t = 2 * (ramanujanSumZ q ((t : Int) - (a : Int)) : K) / (N : K)`
     - `E_full_one_conePrefix`: `E_full N 1 (conePrefix N a) = ((N : K) - 2) ^ 2 / (N : K)`
     - `E_full_conePrefix_of_gt_one`: for `q ∣ N, 1 < q`,
       `E_full N q (conePrefix N a) = 4 * (Nat.totient q : K) / (N : K)`
     - `off_period_energy_conePrefix` & `off_period_filter_energy_conePrefix`: for `P_per ∣ N`,
       `∑_{q ∈ N.divisors, ¬ q ∣ P_per} E_full N q (conePrefix N a) = 4 * ((N : K) - (P_per : K)) / (N : K)`.

Scope notice: These theorems establish exact finite-window identities and T9 cone compatibility
targets; they do not claim a Rule 30 eventual-periodicity exclusion or an all-width nondecay bound.
-/

/-! ### 1. Window Congruence (`0 ≤ t < N`) and Mean-Scale Conductor Energy -/

/-- `Q N m x` depends only on the values of `x` on the finite window `0 ≤ s < N`. -/
theorem Q_congr_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N) (m : Nat)
    {x y : Nat → K} (hxy : ∀ s : Nat, s < N → x s = y s) (t : Nat) :
    Q N m x t = Q N m y t := by
  unfold Q
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact hxy ((t + j * m) % N) (Nat.mod_lt _ hN)

/-- `P N q x` depends only on the values of `x` on the finite window `0 ≤ s < N`. -/
theorem P_congr_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N) (q : Nat)
    {x y : Nat → K} (hxy : ∀ s : Nat, s < N → x s = y s) (t : Nat) :
    P N q x t = P N q y t := by
  unfold P
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Q_congr_on_range hN m hxy t]

/-- `sumInner N` depends only on the values of its arguments on `0 ≤ s < N`. -/
theorem sumInner_congr_on_range {K : Type} [CommRing K] (N : Nat)
    {x1 x2 y1 y2 : Nat → K}
    (hx : ∀ s : Nat, s < N → x1 s = x2 s)
    (hy : ∀ s : Nat, s < N → y1 s = y2 s) :
    sumInner N x1 y1 = sumInner N x2 y2 := by
  unfold sumInner
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hs_lt : s < N := Finset.mem_range.mp hs
  rw [hx s hs_lt, hy s hs_lt]

/-- `F_fold N m x` depends only on the values of `x` on `0 ≤ s < N`. -/
theorem F_fold_congr_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N) (m : Nat)
    {x y : Nat → K} (hxy : ∀ s : Nat, s < N → x s = y s) :
    F_fold N m x = F_fold N m y := by
  unfold F_fold
  exact sumInner_congr_on_range N
    (fun s _ => Q_congr_on_range hN m hxy s)
    (fun s _ => Q_congr_on_range hN m hxy s)

/-- `E_full N q x` depends only on the values of `x` on `0 ≤ s < N`. -/
theorem E_full_congr_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N) (q : Nat)
    {x y : Nat → K} (hxy : ∀ s : Nat, s < N → x s = y s) :
    E_full N q x = E_full N q y := by
  unfold E_full
  exact sumInner_congr_on_range N
    (fun s _ => P_congr_on_range hN q hxy s)
    (fun s _ => P_congr_on_range hN q hxy s)

/-- Mean-scale exact-conductor energy `E_mean N q x = (N : K)⁻¹ * E_full N q x`. -/
def E_mean {K : Type} [Field K] (N q : Nat) (x : Nat → K) : K :=
  (N : K)⁻¹ * E_full N q x

/-- Mean-scale Parseval identity: `∑_{q ∈ N.divisors} E_mean N q x = (N : K)⁻¹ * sumInner N x x`. -/
theorem sum_E_mean_eq_mean_norm_sq {K : Type} [Field K] [CharZero K] {N : Nat}
    (hN : 0 < N) (x : Nat → K) :
    ∑ q ∈ N.divisors, E_mean N q x = (N : K)⁻¹ * sumInner N x x := by
  unfold E_mean
  rw [← Finset.mul_sum, sum_E_full_eq_norm_sq hN x]
  rfl

/-! ### 2. Actual Rule 30 Column-Window Signals and Non-Periodic Window Decomposition -/

/-- T9 spin convention (`2 * C - 1`): `true ↦ 1`, `false ↦ -1`. -/
def spinPM {K : Type} [Field K] (b : Bool) : K :=
  if b then 1 else -1

/-- Walsh/Helix spin convention (`(-1)^C`): `true ↦ -1`, `false ↦ 1`. -/
def spinWalsh {K : Type} [Field K] (b : Bool) : K :=
  if b then -1 else 1

theorem spinPM_eq_neg_spinWalsh {K : Type} [Field K] (b : Bool) :
    spinPM (K := K) b = -spinWalsh (K := K) b := by
  cases b <;> simp [spinPM, spinWalsh]

theorem spinPM_sq {K : Type} [Field K] (b : Bool) :
    spinPM (K := K) b * spinPM (K := K) b = 1 := by
  cases b <;> simp [spinPM]

theorem spinWalsh_sq {K : Type} [Field K] (b : Bool) :
    spinWalsh (K := K) b * spinWalsh (K := K) b = 1 := by
  cases b <;> simp [spinWalsh]

/-- Finite window signal extracted from an arbitrary Boolean trace `f : Nat → Bool` starting at
time `t0 : Nat` using the `spinPM` (`±1`) encoding. No periodicity of `f` is assumed. -/
def boolWindowSignal {K : Type} [Field K] (f : Nat → Bool) (t0 : Nat) (t : Nat) : K :=
  spinPM (f (t0 + t))

/-- Exact-conductor completeness on a finite window `0 ≤ t < N` of any Boolean trace `f`. -/
theorem boolWindowSignal_decomp_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (f : Nat → Bool) (t0 : Nat) {t : Nat} (ht : t < N) :
    ∑ q ∈ N.divisors, P N q (boolWindowSignal (K := K) f t0) t =
      boolWindowSignal (K := K) f t0 t :=
  sum_P_divisors_eq_self_on_range hN (boolWindowSignal f t0) ht

/-- Every `±1` Boolean window of length `N` has sum-scale norm squared equal to `N`. -/
theorem boolWindowSignal_norm_sq {K : Type} [Field K] (N : Nat) (f : Nat → Bool) (t0 : Nat) :
    sumInner N (boolWindowSignal (K := K) f t0) (boolWindowSignal (K := K) f t0) = (N : K) := by
  unfold sumInner boolWindowSignal
  have h1 : ∀ t ∈ Finset.range N,
      spinPM (K := K) (f (t0 + t)) * spinPM (K := K) (f (t0 + t)) = (1 : K) := by
    intro t _
    exact spinPM_sq (f (t0 + t))
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- Sum-scale Parseval identity for any Boolean window signal of positive length `N`:
`∑_{q ∈ N.divisors} E_full N q (boolWindowSignal f t0) = N`. -/
theorem boolWindowSignal_parseval_sum {K : Type} [Field K] [CharZero K] {N : Nat} (hN : 0 < N)
    (f : Nat → Bool) (t0 : Nat) :
    ∑ q ∈ N.divisors, E_full N q (boolWindowSignal (K := K) f t0) = (N : K) := by
  rw [sum_E_full_eq_norm_sq hN]
  exact boolWindowSignal_norm_sq N f t0

/-- Mean-scale Parseval identity for any Boolean window signal of positive length `N`:
`∑_{q ∈ N.divisors} E_mean N q (boolWindowSignal f t0) = 1`. -/
theorem boolWindowSignal_parseval_mean {K : Type} [Field K] [CharZero K] {N : Nat} (hN : 0 < N)
    (f : Nat → Bool) (t0 : Nat) :
    ∑ q ∈ N.divisors, E_mean N q (boolWindowSignal (K := K) f t0) = 1 := by
  have hN0 : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [sum_E_mean_eq_mean_norm_sq hN, boolWindowSignal_norm_sq, inv_mul_cancel₀ hN0]

/-- Canonical kit Rule 30 seed column-window signal at spatial column `p : Int` and start time `t0`. -/
def cellWindowSignal {K : Type} [Field K] (p : Int) (t0 : Nat) (t : Nat) : K :=
  boolWindowSignal (fun s => cell s p) t0 t

/-- Full-line Rule 30 `evol` column-window signal at spatial column `p : Int` and start time `t0`. -/
def evolWindowSignal {K : Type} [Field K] (y : Int → Bool) (p : Int) (t0 : Nat) (t : Nat) : K :=
  boolWindowSignal (fun s => evol y s p) t0 t

/-- Inductive sideways driven left column `C(d, t)` at depth `d` (spatial column `-d`) and time `t`
for centre trace `c` and first right trace `r` (`T9_INITIAL_CONE_v0_1_20261028/REPORT_ROOT.md` §1):
* `C(0, t) = c(t)`
* `C(1, t) = c(t + 1) XOR (c(t) OR r(t))`
* `C(d + 2, t) = C(d + 1, t + 1) XOR (C(d + 1, t) OR C(d, t))`. -/
def drivenLeftCol (c r : Nat → Bool) : Nat → Nat → Bool
  | 0, t => c t
  | 1, t => xor (c (t + 1)) (c t || r t)
  | d + 2, t => xor (drivenLeftCol c r (d + 1) (t + 1)) (drivenLeftCol c r (d + 1) t || drivenLeftCol c r d t)

/-- Driven left column-window signal at depth `d : Nat` and start time `t0 : Nat`. -/
def drivenLeftWindowSignal {K : Type} [Field K] (c r : Nat → Bool) (d t0 : Nat) (t : Nat) : K :=
  boolWindowSignal (drivenLeftCol c r d) t0 t

/-- Paired induction bridging full-line Rule 30 evolution `evol y t (-d)` to `drivenLeftCol c r d t`. -/
theorem evol_neg_eq_drivenLeftCol_pair {y : Int → Bool} {c r : Nat → Bool}
    (hc : ∀ t, evol y t 0 = c t) (hr : ∀ t, evol y t 1 = r t) :
    ∀ d : Nat,
      (∀ t : Nat, evol y t (-(d : Int)) = drivenLeftCol c r d t) ∧
      (∀ t : Nat, evol y t (-((d + 1 : Nat) : Int)) = drivenLeftCol c r (d + 1) t)
  | 0 => ⟨fun t => hc t, fun t => by
      have hleft := evol_left y t 0
      rw [show (0 : Int) - 1 = -((1 : Nat) : Int) by rfl,
          show (0 : Int) + 1 = 1 by rfl,
          hc (t + 1), hc t, hr t] at hleft
      exact hleft⟩
  | d + 1 => by
    obtain ⟨ih0, ih1⟩ := evol_neg_eq_drivenLeftCol_pair hc hr d
    refine ⟨ih1, fun t => ?_⟩
    have hleft := evol_left y t (-((d + 1 : Nat) : Int))
    rw [show -((d + 1 : Nat) : Int) - 1 = -((d + 2 : Nat) : Int) by omega,
        show -((d + 1 : Nat) : Int) + 1 = -(d : Int) by omega,
        ih1 (t + 1), ih1 t, ih0 t] at hleft
    exact hleft

/-- Exact bridge between `Rule30FiniteConfigs.evol` at negative column `-(d : Int)` and
`drivenLeftCol c r d t`. -/
theorem evol_neg_eq_drivenLeftCol {y : Int → Bool} {c r : Nat → Bool}
    (hc : ∀ t, evol y t 0 = c t) (hr : ∀ t, evol y t 1 = r t) (d t : Nat) :
    evol y t (-(d : Int)) = drivenLeftCol c r d t :=
  (evol_neg_eq_drivenLeftCol_pair hc hr d).1 t

/-- Consequently, the `evol` column-window signal at `-(d : Int)` equals `drivenLeftWindowSignal`. -/
theorem evolWindowSignal_neg_eq_drivenLeftWindowSignal {K : Type} [Field K]
    {y : Int → Bool} {c r : Nat → Bool}
    (hc : ∀ t, evol y t 0 = c t) (hr : ∀ t, evol y t 1 = r t) (d t0 t : Nat) :
    evolWindowSignal (K := K) y (-(d : Int)) t0 t = drivenLeftWindowSignal (K := K) c r d t0 t := by
  dsimp [evolWindowSignal, drivenLeftWindowSignal, boolWindowSignal]
  rw [evol_neg_eq_drivenLeftCol hc hr d (t0 + t)]

/-- Exact-conductor decomposition and sum-scale Parseval on finite windows of the canonical kit
`cell` trace (without assuming eventual or global periodicity). -/
theorem cellWindowSignal_decomp_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (p : Int) (t0 : Nat) {t : Nat} (ht : t < N) :
    ∑ q ∈ N.divisors, P N q (cellWindowSignal (K := K) p t0) t =
      cellWindowSignal (K := K) p t0 t :=
  boolWindowSignal_decomp_on_range hN (fun s => cell s p) t0 ht

theorem cellWindowSignal_parseval_sum {K : Type} [Field K] [CharZero K] {N : Nat} (hN : 0 < N)
    (p : Int) (t0 : Nat) :
    ∑ q ∈ N.divisors, E_full N q (cellWindowSignal (K := K) p t0) = (N : K) :=
  boolWindowSignal_parseval_sum hN (fun s => cell s p) t0

/-- Exact-conductor decomposition and sum-scale Parseval on finite windows of `evol`. -/
theorem evolWindowSignal_decomp_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (y : Int → Bool) (p : Int) (t0 : Nat) {t : Nat} (ht : t < N) :
    ∑ q ∈ N.divisors, P N q (evolWindowSignal (K := K) y p t0) t =
      evolWindowSignal (K := K) y p t0 t :=
  boolWindowSignal_decomp_on_range hN (fun s => evol y s p) t0 ht

theorem evolWindowSignal_parseval_sum {K : Type} [Field K] [CharZero K] {N : Nat} (hN : 0 < N)
    (y : Int → Bool) (p : Int) (t0 : Nat) :
    ∑ q ∈ N.divisors, E_full N q (evolWindowSignal (K := K) y p t0) = (N : K) :=
  boolWindowSignal_parseval_sum hN (fun s => evol y s p) t0

/-- Exact-conductor decomposition and sum-scale Parseval on finite windows of `drivenLeftCol`. -/
theorem drivenLeftWindowSignal_decomp_on_range {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (c r : Nat → Bool) (d t0 : Nat) {t : Nat} (ht : t < N) :
    ∑ q ∈ N.divisors, P N q (drivenLeftWindowSignal (K := K) c r d t0) t =
      drivenLeftWindowSignal (K := K) c r d t0 t :=
  boolWindowSignal_decomp_on_range hN (drivenLeftCol c r d) t0 ht

theorem drivenLeftWindowSignal_parseval_sum {K : Type} [Field K] [CharZero K] {N : Nat} (hN : 0 < N)
    (c r : Nat → Bool) (d t0 : Nat) :
    ∑ q ∈ N.divisors, E_full N q (drivenLeftWindowSignal (K := K) c r d t0) = (N : K) :=
  boolWindowSignal_parseval_sum hN (drivenLeftCol c r d) t0

/-! ### 3. Constant Signals, Kronecker Delta `deltaMod`, and Ramanujan Sums -/

/-- Constant signal `constSignal c t = c`. -/
def constSignal {K : Type} (c : K) (_ : Nat) : K := c

theorem isPeriodic_constSignal {K : Type} (m : Nat) (c : K) :
    IsPeriodic m (constSignal c) :=
  fun _ => rfl

/-- `Q N m` fixes every constant signal when `0 < N` and `m ∣ N`. -/
theorem Q_constSignal {K : Type} [Field K] [CharZero K] {N m : Nat}
    (hN : 0 < N) (hm : m ∣ N) (c : K) (t : Nat) :
    Q N m (constSignal c) t = c :=
  Q_eq_self_of_periodic hN hm (isPeriodic_constSignal m c) t

/-- `P N q` projects a constant signal to `c` at `q = 1` and annihilates it for all `q > 1` (`q ∣ N`). -/
theorem P_constSignal {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (c : K) (t : Nat) :
    P N q (constSignal c) t = if q = 1 then c else 0 := by
  have h1 : constSignal c = P N 1 (constSignal c) := by
    funext s
    rw [P_one_eq_Q_one, Q_constSignal hN (one_dvd N) c s]
    rfl
  conv_lhs => rw [h1]
  rw [P_comp_P hN hq (one_dvd N) (constSignal c) t]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_left rfl, P_one_eq_Q_one, Q_constSignal hN (one_dvd N) c t]
    rfl
  · rw [ite_eq_right hq1, ite_eq_right hq1]

/-- Periodic Kronecker delta modulo `N`: `deltaMod N a t = 1` if `t % N = a % N`, else `0`. -/
def deltaMod {K : Type} [Field K] (N a : Nat) (t : Nat) : K :=
  if t % N = a % N then 1 else 0

/-- Complete-residue inner product with `deltaMod N a` evaluates any signal at `a % N`. -/
theorem sumInner_deltaMod_left {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (a : Nat) (f : Nat → K) :
    sumInner N (deltaMod N a) f = f (a % N) := by
  unfold sumInner deltaMod
  have hcongr : ∀ s ∈ Finset.range N,
      (if s % N = a % N then (1 : K) else 0) * f s = if s = a % N then f s else 0 := by
    intro s hs
    have hs_lt : s < N := Finset.mem_range.mp hs
    rw [Nat.mod_eq_of_lt hs_lt]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (Finset.range N) (a % N) f]
  rw [ite_eq_left (Finset.mem_range.mpr (Nat.mod_lt a hN))]

theorem sumInner_comm {K : Type} [CommRing K] (N : Nat) (x y : Nat → K) :
    sumInner N x y = sumInner N y x := by
  unfold sumInner
  refine Finset.sum_congr rfl (fun s _ => mul_comm (x s) (y s))

theorem sumInner_deltaMod_right {K : Type} [Field K] {N : Nat} (hN : 0 < N)
    (a : Nat) (f : Nat → K) :
    sumInner N f (deltaMod N a) = f (a % N) := by
  rw [sumInner_comm, sumInner_deltaMod_left hN a f]

/-- Residue-average projection `Q N m` of `deltaMod N a`: for `0 < N` and `m ∣ N`,
`(Q_m δ_a)(t) = (N/m)⁻¹` if `t ≡ a (mod m)` and `0` otherwise. -/
theorem Q_deltaMod {K : Type} [Field K] {N m : Nat} (hN : 0 < N) (hm : m ∣ N)
    (a t : Nat) :
    Q N m (deltaMod N a) t = if t % m = a % m then ((N / m : Nat) : K)⁻¹ else 0 := by
  rw [Q_eq_resSum hN hm (deltaMod N a) t]
  unfold deltaMod
  have hcongr : ∀ s ∈ resSet N m t,
      (if s % N = a % N then (1 : K) else 0) = if s = a % N then 1 else 0 := by
    intro s hs
    have hs_lt : s < N := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
    rw [Nat.mod_eq_of_lt hs_lt]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' (resSet N m t) (a % N) (fun _ => (1 : K))]
  have hmem : a % N ∈ resSet N m t ↔ t % m = a % m := by
    unfold resSet
    rw [Finset.mem_filter, Finset.mem_range, Nat.mod_mod_of_dvd a hm]
    exact ⟨fun h => h.2.symm, fun h => ⟨Nat.mod_lt a hN, h.symm⟩⟩
  by_cases htm : t % m = a % m
  · have hm_in : a % N ∈ resSet N m t := hmem.mpr htm
    rw [ite_eq_left hm_in, ite_eq_left htm, mul_one]
  · have hm_out : a % N ∉ resSet N m t := fun h => htm (hmem.mp h)
    rw [ite_eq_right hm_out, ite_eq_right htm, mul_zero]

/-- Equivalent form of `Q_deltaMod` with denominator `(N : K)`: for `0 < N` and `m ∣ N`,
`Q N m (deltaMod N a) t = (N : K)⁻¹ * (if t % m = a % m then (m : K) else 0)`. -/
theorem Q_deltaMod_div_N {K : Type} [Field K] [CharZero K] {N m : Nat}
    (hN : 0 < N) (hm : m ∣ N) (a t : Nat) :
    Q N m (deltaMod N a) t = (N : K)⁻¹ * (if t % m = a % m then (m : K) else 0) := by
  rw [Q_deltaMod hN hm a t]
  have hqm_pos : 0 < N / m := div_pos_of_dvd_of_pos hN hm
  have hqm_ne : ((N / m : Nat) : K) ≠ 0 := Nat.cast_ne_zero.mpr hqm_pos.ne'
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : ((N / m : Nat) : K) * (m : K) = (N : K) := by
    exact_mod_cast Nat.div_mul_cancel hm
  have hinv : ((N / m : Nat) : K)⁻¹ = (N : K)⁻¹ * (m : K) := by
    apply mul_left_cancel₀ hqm_ne
    rw [mul_inv_cancel₀ hqm_ne, ← mul_assoc, mul_comm ((N / m : Nat) : K) (N : K)⁻¹,
        mul_assoc, hmul, inv_mul_cancel₀ hN_ne]
  split_ifs
  · exact hinv
  · ring

/-- Divisor-Möbius form of the Ramanujan sum `c_q(t - a)` on `Nat` indices:
`ramanujanSum q t a = ∑_{m ∈ q.divisors} μ(q/m) * (if t % m = a % m then m else 0)`. -/
def ramanujanSum (q t a : Nat) : Int :=
  ∑ m ∈ q.divisors, μ (q / m) * (if t % m = a % m then (m : Int) else 0)

/-- Classical signed-integer Ramanujan sum `c_q(n) = ∑_{m ∈ q.divisors, m ∣ n} μ(q/m) m`. -/
def ramanujanSumZ (q : Nat) (n : Int) : Int :=
  ∑ m ∈ q.divisors, μ (q / m) * (if (m : Int) ∣ n then (m : Int) else 0)

/-- Equivalence of the modular condition `t % m = a % m` and signed integer divisibility
`(m : Int) ∣ (t : Int) - (a : Int)`. -/
theorem mod_eq_iff_int_dvd_sub (m t a : Nat) :
    t % m = a % m ↔ (m : Int) ∣ ((t : Int) - (a : Int)) := by
  have h1 : t % m = a % m ↔ a ≡ t [MOD m] := ⟨fun h => h.symm, fun h => h.symm⟩
  rw [h1, ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]

/-- For all `q, t, a : Nat`, `ramanujanSum q t a = ramanujanSumZ q ((t : Int) - (a : Int))`. -/
theorem ramanujanSum_eq_ramanujanSumZ (q t a : Nat) :
    ramanujanSum q t a = ramanujanSumZ q ((t : Int) - (a : Int)) := by
  unfold ramanujanSum ramanujanSumZ
  refine Finset.sum_congr rfl (fun m _ => ?_)
  by_cases h : t % m = a % m
  · have hdvd : (m : Int) ∣ ((t : Int) - (a : Int)) := (mod_eq_iff_int_dvd_sub m t a).mp h
    rw [ite_eq_left h, ite_eq_left hdvd]
  · have hndvd : ¬ (m : Int) ∣ ((t : Int) - (a : Int)) :=
      fun hd => h ((mod_eq_iff_int_dvd_sub m t a).mpr hd)
    rw [ite_eq_right h, ite_eq_right hndvd]

/-- Möbius-divisor identity for Euler's totient function: for `0 < q`,
`∑_{m ∈ q.divisors} μ(q/m) * m = φ(q)`. -/
theorem sum_moebius_mul_divisors_eq_totient {q : Nat} (hq : 0 < q) :
    ∑ m ∈ q.divisors, μ (q / m) * (m : Int) = (Nat.totient q : Int) := by
  let F1 : Nat → Int := fun d => ∑ m ∈ d.divisors, μ (d / m) * (m : Int)
  let F2 : Nat → Int := fun d => (Nat.totient d : Int)
  have hsum : ∀ m : Nat, m ∣ q → ∑ d ∈ m.divisors, F1 d = ∑ d ∈ m.divisors, F2 d := by
    intro m hm
    have hm0 : 0 < m := pos_of_dvd_of_pos hq hm
    have hL : ∑ d ∈ m.divisors, F1 d = (m : Int) :=
      moebius_sum_divisors_eq (fun d => (d : Int)) hm0
    have hR : ∑ d ∈ m.divisors, F2 d = (m : Int) := by
      unfold F2
      exact_mod_cast Nat.sum_totient m
    rw [hL, hR]
  exact moebius_unique_of_sum_divisors_eq_on_dvd hq hsum (dvd_refl q)

/-- Diagonal evaluation of the Ramanujan sum: for `0 < q` and `t % q = a % q`,
`ramanujanSum q t a = φ(q)`. -/
theorem ramanujanSum_of_mod_eq {q : Nat} (hq : 0 < q) {t a : Nat} (hta : t % q = a % q) :
    ramanujanSum q t a = (Nat.totient q : Int) := by
  unfold ramanujanSum
  have hcongr : ∀ m ∈ q.divisors,
      μ (q / m) * (if t % m = a % m then (m : Int) else 0) = μ (q / m) * (m : Int) := by
    intro m hm
    have hmq : m ∣ q := Nat.dvd_of_mem_divisors hm
    have htm : t % m = a % m := by
      rw [← Nat.mod_mod_of_dvd t hmq, hta, Nat.mod_mod_of_dvd a hmq]
    rw [ite_eq_left htm]
  rw [Finset.sum_congr rfl hcongr]
  exact sum_moebius_mul_divisors_eq_totient hq

theorem ramanujanSum_diag_eq_totient {q : Nat} (hq : 0 < q) (a : Nat) :
    ramanujanSum q a a = (Nat.totient q : Int) :=
  ramanujanSum_of_mod_eq hq rfl

theorem ramanujanSumZ_zero_eq_totient {q : Nat} (hq : 0 < q) :
    ramanujanSumZ q 0 = (Nat.totient q : Int) := by
  have h := ramanujanSum_diag_eq_totient hq 0
  rwa [ramanujanSum_eq_ramanujanSumZ, sub_self] at h

/-- Exact-conductor projection `P N q` of `deltaMod N a`: for `0 < N` and `q ∣ N`,
`P N q (deltaMod N a) t = (ramanujanSum q t a : K) / (N : K)`. -/
theorem P_deltaMod_ramanujanSum {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (a t : Nat) :
    P N q (deltaMod N a) t = (ramanujanSum q t a : K) / (N : K) := by
  unfold P
  have hcongr : ∀ m ∈ q.divisors,
      (μ (q / m) : K) * Q N m (deltaMod N a) t =
        (N : K)⁻¹ * ((μ (q / m) : K) * (if t % m = a % m then (m : K) else 0)) := by
    intro m hm
    have hmN : m ∣ N := dvd_trans (Nat.dvd_of_mem_divisors hm) hq
    rw [Q_deltaMod_div_N hN hmN a t]
    ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  have hcast : (ramanujanSum q t a : K) =
      ∑ m ∈ q.divisors, (μ (q / m) : K) * (if t % m = a % m then (m : K) else 0) := by
    unfold ramanujanSum
    push_cast
    refine Finset.sum_congr rfl (fun m _ => ?_)
    split_ifs <;> simp
  rw [← hcast, div_eq_mul_inv, mul_comm]

/-- Signed-difference form: `P N q (deltaMod N a) t = (ramanujanSumZ q ((t : Int) - (a : Int)) : K) / (N : K)`. -/
theorem P_deltaMod {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (a t : Nat) :
    P N q (deltaMod N a) t = (ramanujanSumZ q ((t : Int) - (a : Int)) : K) / (N : K) := by
  rw [P_deltaMod_ramanujanSum hN hq a t, ramanujanSum_eq_ramanujanSumZ]

/-- Full exact-conductor energy of `deltaMod N a`: for `0 < N` and `q ∣ N`,
`E_full N q (deltaMod N a) = φ(q) / N`. -/
theorem E_full_deltaMod {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (a : Nat) :
    E_full N q (deltaMod N a) = (Nat.totient q : K) / (N : K) := by
  have hq0 : 0 < q := pos_of_dvd_of_pos hN hq
  rw [E_full_eq_inner_P hN hq (deltaMod N a),
      sumInner_deltaMod_left hN a (P N q (deltaMod N a)),
      P_deltaMod_ramanujanSum hN hq a (a % N)]
  have hmod : (a % N) % q = a % q := Nat.mod_mod_of_dvd a hq
  rw [ramanujanSum_of_mod_eq hq0 hmod]
  push_cast
  rfl

/-! ### 4. T9 Initial-Cone Prefix `x = -1 + 2 δ_a` and `N = s + 1, a = N - 1` -/

/-- General cone-prefix vector `conePrefix N a t = -1 + 2 * deltaMod N a t`. -/
def conePrefix {K : Type} [Field K] (N a : Nat) (t : Nat) : K :=
  -1 + 2 * deltaMod N a t

/-- T9 initial-cone prefix on window length `N = s + 1` with terminal black sample at `a = s = N - 1`. -/
def conePrefixT9 {K : Type} [Field K] (s : Nat) (t : Nat) : K :=
  conePrefix (s + 1) s t

/-- If the driven left column at depth `d` satisfies the T9 initial-cone prefix condition
(`drivenLeftCol c r d t = false` for `0 ≤ t < s` and `drivenLeftCol c r d s = true`), then on the
entire finite window `0 ≤ t < s + 1`, `drivenLeftWindowSignal c r d 0` equals `conePrefixT9 s`. -/
theorem drivenLeftWindowSignal_eq_conePrefixT9_on_range {K : Type} [Field K]
    {c r : Nat → Bool} {d s : Nat}
    (hwhite : ∀ t : Nat, t < s → drivenLeftCol c r d t = false)
    (hblack : drivenLeftCol c r d s = true)
    {t : Nat} (ht : t < s + 1) :
    drivenLeftWindowSignal (K := K) c r d 0 t = conePrefixT9 (K := K) s t := by
  unfold drivenLeftWindowSignal boolWindowSignal conePrefixT9 conePrefix deltaMod
  rw [Nat.zero_add, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (Nat.lt_succ_self s)]
  by_cases hts : t = s
  · subst hts
    rw [hblack, ite_eq_left rfl]
    unfold spinPM
    simp
    ring
  · have hlt : t < s := by omega
    rw [hwhite t hlt, ite_eq_right hts]
    unfold spinPM
    simp

/-- Consequently, under the T9 cone condition at depth `d`, every exact-conductor component
`P (s + 1) q` of the actual driven left column window equals `P (s + 1) q (conePrefixT9 s)`. -/
theorem P_drivenLeftWindowSignal_eq_conePrefixT9 {K : Type} [Field K]
    {c r : Nat → Bool} {d s : Nat}
    (hwhite : ∀ t : Nat, t < s → drivenLeftCol c r d t = false)
    (hblack : drivenLeftCol c r d s = true)
    (q t : Nat) :
    P (s + 1) q (drivenLeftWindowSignal (K := K) c r d 0) t =
      P (s + 1) q (conePrefixT9 (K := K) s) t :=
  P_congr_on_range (Nat.succ_pos s) q
    (fun _ hu => drivenLeftWindowSignal_eq_conePrefixT9_on_range hwhite hblack hu) t

/-- Under the T9 cone condition at depth `d`, every full conductor energy `E_full (s + 1) q` of the
actual driven left column window equals `E_full (s + 1) q (conePrefixT9 s)`. -/
theorem E_full_drivenLeftWindowSignal_eq_conePrefixT9 {K : Type} [Field K]
    {c r : Nat → Bool} {d s : Nat}
    (hwhite : ∀ t : Nat, t < s → drivenLeftCol c r d t = false)
    (hblack : drivenLeftCol c r d s = true)
    (q : Nat) :
    E_full (s + 1) q (drivenLeftWindowSignal (K := K) c r d 0) =
      E_full (s + 1) q (conePrefixT9 (K := K) s) :=
  E_full_congr_on_range (Nat.succ_pos s) q
    (fun _ hu => drivenLeftWindowSignal_eq_conePrefixT9_on_range hwhite hblack hu)

/-- Decomposition of `conePrefix N a` into `constSignal (-1) + 2 • deltaMod N a` under `Q N m`. -/
theorem Q_conePrefix {K : Type} [Field K] [CharZero K] {N m : Nat}
    (hN : 0 < N) (hm : m ∣ N) (a t : Nat) :
    Q N m (conePrefix (K := K) N a) t = -1 + 2 * Q N m (deltaMod (K := K) N a) t := by
  have hfun : conePrefix (K := K) N a = fun s => constSignal (-1 : K) s + 2 * deltaMod (K := K) N a s := rfl
  rw [hfun, Q_add, Q_constSignal hN hm (-1 : K) t, Q_smul]

/-- Decomposition of `conePrefix N a` under `P N q`. -/
theorem P_conePrefix_decomp {K : Type} [Field K] [CharZero K] (N q a t : Nat) :
    P N q (conePrefix (K := K) N a) t =
      P N q (constSignal (-1 : K)) t + 2 * P N q (deltaMod (K := K) N a) t := by
  have hfun : conePrefix (K := K) N a = fun s => constSignal (-1 : K) s + 2 * deltaMod (K := K) N a s := rfl
  rw [hfun, P_add, P_smul]

/-- **Milestone C Target 1 (`P_1 x = (2 - N) / N`):**
For `0 < N`, `P N 1 (conePrefix N a) t = (2 - (N : K)) / (N : K)`. -/
theorem P_one_conePrefix {K : Type} [Field K] [CharZero K] {N : Nat}
    (hN : 0 < N) (a t : Nat) :
    P N 1 (conePrefix (K := K) N a) t = (2 - (N : K)) / (N : K) := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [P_conePrefix_decomp, P_constSignal hN (one_dvd N) (-1 : K) t, ite_eq_left rfl,
      P_deltaMod_ramanujanSum hN (one_dvd N) a t,
      ramanujanSum_of_mod_eq Nat.one_pos (by simp [Nat.mod_one])]
  simp [Nat.totient_one]
  apply mul_right_cancel₀ hN_ne
  rw [div_mul_cancel₀ _ hN_ne, add_mul, mul_assoc, inv_mul_cancel₀ hN_ne]
  ring

/-- **Milestone C Target 2 (`P_q x(t) = 2 * c_q(t - a) / N` for `q > 1, q ∣ N`):**
For `0 < N`, `q ∣ N`, and `1 < q`,
`P N q (conePrefix N a) t = 2 * (ramanujanSumZ q ((t : Int) - (a : Int)) : K) / (N : K)`. -/
theorem P_conePrefix_of_gt_one {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (hq1 : 1 < q) (a t : Nat) :
    P N q (conePrefix (K := K) N a) t =
      2 * (ramanujanSumZ q ((t : Int) - (a : Int)) : K) / (N : K) := by
  have hne1 : q ≠ 1 := by omega
  rw [P_conePrefix_decomp, P_constSignal hN hq (-1 : K) t, ite_eq_right hne1,
      P_deltaMod hN hq a t]
  ring

theorem P_conePrefix_ramanujanSum_of_gt_one {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (hq1 : 1 < q) (a t : Nat) :
    P N q (conePrefix (K := K) N a) t = 2 * (ramanujanSum q t a : K) / (N : K) := by
  rw [P_conePrefix_of_gt_one hN hq hq1 a t, ramanujanSum_eq_ramanujanSumZ]

/-- **Milestone C Target 3 (`E_1 = (N - 2)^2 / N`):**
For `0 < N`, `E_full N 1 (conePrefix N a) = ((N : K) - 2) ^ 2 / (N : K)`. -/
theorem E_full_one_conePrefix {K : Type} [Field K] [CharZero K] {N : Nat}
    (hN : 0 < N) (a : Nat) :
    E_full N 1 (conePrefix (K := K) N a) = ((N : K) - 2) ^ 2 / (N : K) := by
  have hN_ne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold E_full sumInner
  have hcongr : ∀ t ∈ Finset.range N,
      P N 1 (conePrefix (K := K) N a) t * P N 1 (conePrefix (K := K) N a) t =
        ((2 - (N : K)) / (N : K)) * ((2 - (N : K)) / (N : K)) := by
    intro t _
    rw [P_one_conePrefix hN a t]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  apply mul_right_cancel₀ hN_ne
  rw [div_mul_cancel₀ _ hN_ne]
  have h1 : (2 - (N : K)) / (N : K) * (N : K) = 2 - (N : K) := div_mul_cancel₀ _ hN_ne
  calc (N : K) * ((2 - (N : K)) / (N : K) * ((2 - (N : K)) / (N : K))) * (N : K)
      = ((2 - (N : K)) / (N : K) * (N : K)) * ((2 - (N : K)) / (N : K) * (N : K)) := by ring
    _ = (2 - (N : K)) * (2 - (N : K)) := by rw [h1]
    _ = ((N : K) - 2) ^ 2 := by ring

/-- **Milestone C Target 4 (`E_q = 4 * φ(q) / N` for `q > 1, q ∣ N`):**
For `0 < N`, `q ∣ N`, and `1 < q`,
`E_full N q (conePrefix N a) = 4 * (Nat.totient q : K) / (N : K)`. -/
theorem E_full_conePrefix_of_gt_one {K : Type} [Field K] [CharZero K] {N q : Nat}
    (hN : 0 < N) (hq : q ∣ N) (hq1 : 1 < q) (a : Nat) :
    E_full N q (conePrefix (K := K) N a) = 4 * (Nat.totient q : K) / (N : K) := by
  have hne1 : q ≠ 1 := by omega
  have hP : ∀ t : Nat, P N q (conePrefix (K := K) N a) t = 2 * P N q (deltaMod N a) t := by
    intro t
    rw [P_conePrefix_decomp, P_constSignal hN hq (-1 : K) t, ite_eq_right hne1, zero_add]
  have hE : E_full N q (conePrefix (K := K) N a) = 4 * E_full N q (deltaMod (K := K) N a) := by
    unfold E_full sumInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hP t]
    ring
  rw [hE, E_full_deltaMod hN hq a]
  ring

/-- Exact period-projected energy `F_fold N m (conePrefix N a)` for `0 < N` and `m ∣ N`:
`F_fold N m (conePrefix N a) = ((N - 2)^2 + 4 * (m - 1)) / N`. -/
theorem F_fold_conePrefix {K : Type} [Field K] [CharZero K] {N m : Nat}
    (hN : 0 < N) (hm : m ∣ N) (a : Nat) :
    F_fold N m (conePrefix (K := K) N a) = (((N : K) - 2) ^ 2 + 4 * ((m : K) - 1)) / (N : K) := by
  have hm0 : 0 < m := pos_of_dvd_of_pos hN hm
  rw [← sum_E_full_divisors_eq_F_fold hN hm (conePrefix N a)]
  have h1_mem : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, hm0.ne'⟩
  rw [← Finset.sum_erase_add m.divisors (fun q => E_full N q (conePrefix (K := K) N a)) h1_mem]
  have herase : ∀ q ∈ m.divisors.erase 1,
      E_full N q (conePrefix (K := K) N a) = 4 * (Nat.totient q : K) / (N : K) := by
    intro q hq
    have hq_mem : q ∈ m.divisors := Finset.mem_of_mem_erase hq
    have hq_ne1 : q ≠ 1 := Finset.ne_of_mem_erase hq
    have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_divisors hq_mem
    have hq_dvd_N : q ∣ N := dvd_trans hq_dvd_m hm
    have hq_pos : 0 < q := pos_of_dvd_of_pos hm0 hq_dvd_m
    have hq_gt1 : 1 < q := by omega
    exact E_full_conePrefix_of_gt_one hN hq_dvd_N hq_gt1 a
  rw [Finset.sum_congr rfl herase, E_full_one_conePrefix hN a]
  have htot_erase :
      (∑ q ∈ m.divisors.erase 1, (4 * (Nat.totient q : K) / (N : K))) +
        4 * (Nat.totient 1 : K) / (N : K) =
      ∑ q ∈ m.divisors, (4 * (Nat.totient q : K) / (N : K)) :=
    Finset.sum_erase_add m.divisors (fun q => 4 * (Nat.totient q : K) / (N : K)) h1_mem
  have htot_sum :
      ∑ q ∈ m.divisors, (4 * (Nat.totient q : K) / (N : K)) = 4 * (m : K) / (N : K) := by
    have hfactor : ∀ q ∈ m.divisors,
        4 * (Nat.totient q : K) / (N : K) = (4 / (N : K)) * (Nat.totient q : K) := by
      intro q _
      ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
    have hsum_nat : (∑ q ∈ m.divisors, (Nat.totient q : K)) = (m : K) := by
      exact_mod_cast Nat.sum_totient m
    rw [hsum_nat]
    ring
  rw [Nat.totient_one, Nat.cast_one] at htot_erase
  have hsub :
      ∑ q ∈ m.divisors.erase 1, (4 * (Nat.totient q : K) / (N : K)) =
        4 * (m : K) / (N : K) - 4 * 1 / (N : K) :=
    eq_sub_of_add_eq (htot_erase.trans htot_sum)
  rw [hsub]
  ring

/-- General off-period energy identity for any signal `x` and period `P_per ∣ N`:
`∑_{q ∈ N.divisors \ P_per.divisors} E_full N q x = F_fold N N x - F_fold N P_per x`. -/
theorem sum_E_full_sdiff_divisors_eq_sub_F_fold {K : Type} [Field K] [CharZero K] {N P_per : Nat}
    (hN : 0 < N) (hP : P_per ∣ N) (x : Nat → K) :
    ∑ q ∈ N.divisors \ P_per.divisors, E_full N q x =
      F_fold N N x - F_fold N P_per x := by
  have hsub : P_per.divisors ⊆ N.divisors := Nat.divisors_subset_of_dvd hN.ne' hP
  have hsplit := Finset.sum_sdiff (s₁ := P_per.divisors) (s₂ := N.divisors)
    (f := fun q => E_full N q x) hsub
  rw [sum_E_full_divisors_eq_F_fold hN hP x,
      sum_E_full_divisors_eq_F_fold hN (dvd_refl N) x] at hsplit
  exact eq_sub_of_add_eq hsplit

/-- **Milestone C Target 5 (`∑_{q ∣ N, q ∤ P} E_q = 4 * (N - P) / N` for `P ∣ N`):**
In set-difference form `N.divisors \ P_per.divisors`: -/
theorem off_period_energy_conePrefix {K : Type} [Field K] [CharZero K] {N P_per : Nat}
    (hN : 0 < N) (hP : P_per ∣ N) (a : Nat) :
    ∑ q ∈ N.divisors \ P_per.divisors, E_full N q (conePrefix (K := K) N a) =
      4 * ((N : K) - (P_per : K)) / (N : K) := by
  rw [sum_E_full_sdiff_divisors_eq_sub_F_fold hN hP (conePrefix N a),
      F_fold_conePrefix hN (dvd_refl N) a,
      F_fold_conePrefix hN hP a]
  ring

/-- **Milestone C Target 5 (Filter Form):**
For `0 < N` and `P_per ∣ N`,
`∑_{q ∈ N.divisors.filter (fun q => ¬ q ∣ P_per)} E_full N q (conePrefix N a) = 4 * (N - P_per) / N`. -/
theorem off_period_filter_energy_conePrefix {K : Type} [Field K] [CharZero K] {N P_per : Nat}
    (hN : 0 < N) (hP : P_per ∣ N) (a : Nat) :
    ∑ q ∈ N.divisors.filter (fun q => ¬ q ∣ P_per), E_full N q (conePrefix (K := K) N a) =
      4 * ((N : K) - (P_per : K)) / (N : K) := by
  have hP0 : 0 < P_per := pos_of_dvd_of_pos hN hP
  have hset : N.divisors.filter (fun q => ¬ q ∣ P_per) = N.divisors \ P_per.divisors := by
    ext q
    simp [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_divisors, hP0.ne']
  rw [hset]
  exact off_period_energy_conePrefix hN hP a

/-- Mean-scale off-period energy for `conePrefix N a` (`4 * (N - P_per) / N^2`): -/
theorem off_period_mean_energy_conePrefix {K : Type} [Field K] [CharZero K] {N P_per : Nat}
    (hN : 0 < N) (hP : P_per ∣ N) (a : Nat) :
    ∑ q ∈ N.divisors.filter (fun q => ¬ q ∣ P_per), E_mean N q (conePrefix (K := K) N a) =
      4 * ((N : K) - (P_per : K)) / (N : K) ^ 2 := by
  unfold E_mean
  rw [← Finset.mul_sum, off_period_filter_energy_conePrefix hN hP a]
  ring

/-- Direct T9 specialization (`N = s + 1, a = s = N - 1`) bundling all five Milestone C targets. -/
theorem conePrefixT9_targets {K : Type} [Field K] [CharZero K] (s t : Nat)
    {q P_per : Nat} (hq : q ∣ s + 1) (hq1 : 1 < q) (hP : P_per ∣ s + 1) :
    P (s + 1) 1 (conePrefixT9 (K := K) s) t = (2 - ((s + 1 : Nat) : K)) / ((s + 1 : Nat) : K) ∧
    P (s + 1) q (conePrefixT9 (K := K) s) t =
      2 * (ramanujanSumZ q ((t : Int) - (s : Int)) : K) / ((s + 1 : Nat) : K) ∧
    E_full (s + 1) 1 (conePrefixT9 (K := K) s) =
      (((s + 1 : Nat) : K) - 2) ^ 2 / ((s + 1 : Nat) : K) ∧
    E_full (s + 1) q (conePrefixT9 (K := K) s) =
      4 * (Nat.totient q : K) / ((s + 1 : Nat) : K) ∧
    ∑ r ∈ (s + 1).divisors.filter (fun r => ¬ r ∣ P_per),
        E_full (s + 1) r (conePrefixT9 (K := K) s) =
      4 * (((s + 1 : Nat) : K) - (P_per : K)) / ((s + 1 : Nat) : K) := by
  have hN : 0 < s + 1 := Nat.succ_pos s
  exact ⟨P_one_conePrefix hN s t,
         P_conePrefix_of_gt_one hN hq hq1 s t,
         E_full_one_conePrefix hN s,
         E_full_conePrefix_of_gt_one hN hq hq1 s,
         off_period_filter_energy_conePrefix hN hP s⟩

end Ruliology.CellularAutomata.FVLTRule30WindowBridgeV1
