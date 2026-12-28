import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped Classical

namespace D55Dynamics

noncomputable section

/-- Dyadic band of squarefree integers coprime to 6 in `(X / 2, X]`. -/
def band (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6)

/-- Zero-spin dyadic signed sum `V(X)`. -/
def V (X : ℕ) : ℤ :=
  ∑ n ∈ band X, moebius n

/-- Indicator Möbius weight on squarefree coprime-6 integers. -/
def bandWeight (n : ℕ) : ℤ :=
  if Squarefree n ∧ n.Coprime 6 then moebius n else 0

/-- Smooth sector at threshold `y`: all prime factors `≤ y`. -/
def smoothAt (X y : ℕ) : Finset ℕ :=
  (band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y)

/-- Large-prime sector at threshold `y`: exists prime factor `> y`. -/
def largeAt (X y : ℕ) : Finset ℕ :=
  (band X).filter (fun n => ∃ p, p.Prime ∧ y < p ∧ p ∣ n)

def S_at (X y : ℕ) : ℤ := ∑ n ∈ smoothAt X y, moebius n
def L_at (X y : ℕ) : ℤ := ∑ n ∈ largeAt X y, moebius n

/-! ## 1. Centering Contributes Zero Algebraic Saving -/

theorem V_eq_S_add_L_at (X y : ℕ) : V X = S_at X y + L_at X y := by
  unfold V S_at L_at smoothAt largeAt
  have hunion : band X =
      (band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y) ∪
      (band X).filter (fun n => ∃ p, p.Prime ∧ y < p ∧ p ∣ n) := by
    ext n
    simp only [mem_union, mem_filter]
    constructor
    · intro hn
      by_cases h : ∃ p, p.Prime ∧ y < p ∧ p ∣ n
      · exact Or.inr ⟨hn, h⟩
      · left
        refine ⟨hn, fun p hp hd => ?_⟩
        by_contra hgt
        push Not at hgt
        exact h ⟨p, hp, hgt, hd⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj : Disjoint
      ((band X).filter (fun n => ∀ p, p.Prime → p ∣ n → p ≤ y))
      ((band X).filter (fun n => ∃ p, p.Prime ∧ y < p ∧ p ∣ n)) := by
    refine disjoint_left.mpr (fun n h1 h2 => ?_)
    obtain ⟨_, hall⟩ := mem_filter.mp h1
    obtain ⟨_, p, hp, hgt, hd⟩ := mem_filter.mp h2
    have := hall p hp hd
    omega
  conv_lhs => rw [hunion]
  rw [sum_union hdisj]

/-- Subtracting any centering function `D` from `L` and adding `D` to `S` leaves their sum
identically equal to `V(X)`. -/
theorem centering_sum_eq_V (X y : ℕ) (D : ℝ) :
    ((L_at X y : ℝ) - D) + ((S_at X y : ℝ) + D) = (V X : ℝ) := by
  have h : (V X : ℝ) = (S_at X y : ℝ) + (L_at X y : ℝ) := by exact_mod_cast V_eq_S_add_L_at X y
  linarith

theorem centering_abs_lower_bound (X y : ℕ) (D : ℝ) :
    |(V X : ℝ)| ≤ |(L_at X y : ℝ) - D| + |(S_at X y : ℝ) + D| := by
  rw [← centering_sum_eq_V X y D]
  exact abs_add_le _ _

/-! ## 2. Exact Arrival and Departure Increment for `V(X)` -/

lemma V_eq_sum_bandWeight (X : ℕ) : V X = ∑ n ∈ Ioc (X / 2) X, bandWeight n := by
  unfold V band bandWeight
  rw [sum_filter]

/-- Exact single-step increment `V(X + 1) - V(X)`: upper-endpoint arrival at `X + 1` minus
lower-endpoint departure at `(X + 1) / 2` when `X + 1` is even. -/
theorem V_step_exact (X : ℕ) :
    V (X + 1) - V X =
      bandWeight (X + 1) - (if Even (X + 1) then bandWeight ((X + 1) / 2) else 0) := by
  rw [V_eq_sum_bandWeight (X + 1), V_eq_sum_bandWeight X]
  by_cases hev : Even (X + 1)
  · obtain ⟨m, hm⟩ := hev
    have hdiv1 : (X + 1) / 2 = m := by omega
    have hdiv0 : X / 2 = m - 1 := by omega
    have hm_pos : 1 ≤ m := by omega
    have hI1 : Ioc m (X + 1) = insert (X + 1) (Ioc m X) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    have hI0 : Ioc (m - 1) X = insert m (Ioc m X) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : X + 1 ∉ Ioc m X := by simp [mem_Ioc]
    have hnot0 : m ∉ Ioc m X := by simp [mem_Ioc]
    have hev1 : Even (X + 1) := ⟨m, hm⟩
    simp only [hev1, ite_true]
    rw [hdiv1, hdiv0, hI1, hI0, sum_insert hnot1, sum_insert hnot0]
    ring
  · have hdiv_eq : (X + 1) / 2 = X / 2 := by
      rcases Nat.even_or_odd (X + 1) with h | ⟨m, hm⟩
      · exact absurd h hev
      · omega
    have hI1 : Ioc (X / 2) (X + 1) = insert (X + 1) (Ioc (X / 2) X) := by
      ext n; simp only [mem_Ioc, mem_insert]; omega
    have hnot1 : X + 1 ∉ Ioc (X / 2) X := by simp [mem_Ioc]
    simp only [hev, ite_false]
    rw [hdiv_eq, hI1, sum_insert hnot1]
    ring

/-- Interval telescoping: `V(X₁ + k) - V(X₁)` is strictly the sum of endpoint arrivals minus
endpoint departures over the interval. -/
theorem V_interval_telescoping (X₁ k : ℕ) :
    V (X₁ + k) - V X₁ =
      ∑ j ∈ range k,
        (bandWeight (X₁ + j + 1) - (if Even (X₁ + j + 1) then bandWeight ((X₁ + j + 1) / 2) else 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    have hstep := V_step_exact (X₁ + k)
    have hadd : X₁ + (k + 1) = X₁ + k + 1 := by omega
    rw [hadd]
    linarith

/-! ## 3. Exact Threshold-Shift Migrations: Opposite Signs, Zero at Composites, `±V(p - 1)` at Prime Squares -/

/-- Shifting any threshold `y → y + 1` at fixed `X` produces exact opposite signed migrations
between `L_at` and `S_at`, summing identically to `0`. -/
theorem threshold_shift_exact_opposite (X y : ℕ) :
    (L_at X (y + 1) - L_at X y) + (S_at X (y + 1) - S_at X y) = 0 := by
  have h1 := V_eq_S_add_L_at X y
  have h2 := V_eq_S_add_L_at X (y + 1)
  linarith

/-- At a composite threshold `y + 1`, zero surviving elements migrate between sectors. -/
theorem composite_threshold_zero_migration {X y : ℕ} (hnp : ¬ (y + 1).Prime) :
    L_at X (y + 1) = L_at X y ∧ S_at X (y + 1) = S_at X y := by
  have hS : smoothAt X (y + 1) = smoothAt X y := by
    ext n
    simp only [smoothAt, mem_filter]
    constructor
    · rintro ⟨hn, hall⟩
      refine ⟨hn, fun p hp hd => ?_⟩
      have hle := hall p hp hd
      have hne : p ≠ y + 1 := fun heq => hnp (heq ▸ hp)
      omega
    · rintro ⟨hn, hall⟩
      exact ⟨hn, fun p hp hd => (hall p hp hd).trans (Nat.le_succ y)⟩
  have hS_eq : S_at X (y + 1) = S_at X y := by unfold S_at; rw [hS]
  have hopp := threshold_shift_exact_opposite X y
  exact ⟨by linarith, hS_eq⟩

/-- At a prime-square threshold `X = p² - 1` (`p ≥ 5` prime), shifting `y` from `p - 1` to `p`
migrates exactly `(band (p - 1)).image (p * ·)` from `largeAt` to `smoothAt`, giving exact
opposite shifts `ΔL = +V(p - 1)` and `ΔS = -V(p - 1)`. -/
theorem prime_square_migration_exact {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    L_at (p * p - 1) p - L_at (p * p - 1) (p - 1) = V (p - 1) ∧
    S_at (p * p - 1) p - S_at (p * p - 1) (p - 1) = -V (p - 1) := by
  set X := p * p - 1
  have hp6 : p.Coprime 6 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hle := Nat.le_of_dvd (by decide) hd
    have hne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp (by decide)
    have hp5eq : p = 5 := by omega
    subst hp5eq; exact absurd hd (by decide)
  have hsub : smoothAt X (p - 1) ⊆ smoothAt X p := by
    intro n hn
    obtain ⟨hb, hall⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hb, fun q hq hd => (hall q hq hd).trans (Nat.sub_le p 1)⟩
  -- Identify the migrating set `smoothAt X p \ smoothAt X (p - 1)` with `(band (p - 1)).image (p * ·)`
  have hmig_set : smoothAt X p \ smoothAt X (p - 1) = (band (p - 1)).image (fun d => p * d) := by
    ext n
    simp only [mem_sdiff, smoothAt, mem_filter, mem_image, band, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨hlo, hhi⟩, hsq, hcop6⟩, hall_p⟩, hnot⟩
      have hex : ∃ q, q.Prime ∧ q ∣ n ∧ p - 1 < q := by
        by_contra hnone
        push Not at hnone
        exact hnot ⟨⟨⟨hlo, hhi⟩, hsq, hcop6⟩, hnone⟩
      obtain ⟨q, hq, hqdvd, hqgt⟩ := hex
      have hqp : q = p := by have := hall_p q hq hqdvd; omega
      subst q
      obtain ⟨d, rfl⟩ := hqdvd
      have hd_le : d ≤ p - 1 := by
        by_contra hge
        push Not at hge
        have : p * p ≤ p * d := Nat.mul_le_mul_left p (by omega)
        omega
      have hd_lo : (p - 1) / 2 < d := by
        have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hp_odd
        -- p = 2k + 1, X = 4k^2 + 4k, X/2 = 2k^2 + 2k, (p-1)/2 = k
        have hX2 : X / 2 = 2 * k * k + 2 * k := by
          have hXeq : X = 2 * (2 * k * k + 2 * k) := by
            have : p * p = 2 * (2 * k * k + 2 * k) + 1 := by rw [hk]; ring
            omega
          rw [hXeq, Nat.mul_div_right _ (by decide)]
        have hp12 : (p - 1) / 2 = k := by omega
        rw [hp12]
        by_contra hle
        push Not at hle
        have hmul : p * d ≤ (2 * k + 1) * k := by
          rw [hk]; exact Nat.mul_le_mul_left (2 * k + 1) hle
        have hbound : (2 * k + 1) * k ≤ 2 * k * k + 2 * k := by nlinarith
        omega
      exact ⟨d, ⟨⟨hd_lo, hd_le⟩, hsq.squarefree_of_dvd (dvd_mul_left d p),
        hcop6.coprime_dvd_left (dvd_mul_left d p)⟩, rfl⟩
    · rintro ⟨d, ⟨⟨hd_lo, hd_le⟩, hsqd, hcop6d⟩, rfl⟩
      have hd_lt_p : d < p := by omega
      have hd_pos : 0 < d := by omega
      have hpd_cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun hdvd =>
        not_le_of_gt hd_lt_p (Nat.le_of_dvd hd_pos hdvd))
      have hhi : p * d ≤ X := by
        have h1 : p * d ≤ p * (p - 1) := Nat.mul_le_mul_left p hd_le
        have h2 : p * (p - 1) + p = p * p := by
          calc p * (p - 1) + p = p * (p - 1 + 1) := by ring
            _ = p * p := by rw [Nat.sub_add_cancel (by omega)]
        omega
      have hlo : X / 2 < p * d := by
        have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
        obtain ⟨k, hk⟩ := hp_odd
        have hX2 : X / 2 = 2 * k * k + 2 * k := by
          have hXeq : X = 2 * (2 * k * k + 2 * k) := by
            have : p * p = 2 * (2 * k * k + 2 * k) + 1 := by rw [hk]; ring
            omega
          rw [hXeq, Nat.mul_div_right _ (by decide)]
        have hk_lt : k < d := by omega
        have hmul : (2 * k + 1) * (k + 1) ≤ p * d := by
          rw [hk]; exact Nat.mul_le_mul_left (2 * k + 1) (by omega)
        have hgt : 2 * k * k + 2 * k < (2 * k + 1) * (k + 1) := by nlinarith
        omega
      have hall_p : ∀ q, q.Prime → q ∣ p * d → q ≤ p := by
        intro q hq hqdvd
        rcases hq.dvd_mul.mp hqdvd with hqp | hqd
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
        · exact (Nat.le_of_dvd hd_pos hqd).trans (le_of_lt hd_lt_p)
      refine ⟨⟨⟨⟨hlo, hhi⟩, (Nat.squarefree_mul hpd_cop).mpr ⟨hp.squarefree, hsqd⟩,
        hp6.mul_left hcop6d⟩, hall_p⟩, ?_⟩
      intro hmem
      have := hmem.2 p hp (dvd_mul_right p d)
      omega
  have hS_diff : S_at X p - S_at X (p - 1) = ∑ n ∈ smoothAt X p \ smoothAt X (p - 1), moebius n := by
    unfold S_at
    have := sum_sdiff hsub (f := moebius)
    linarith
  rw [hmig_set, sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)] at hS_diff
  have hmig_val : ∑ d ∈ band (p - 1), moebius (p * d) = -V (p - 1) := by
    unfold V
    rw [← sum_neg_distrib]
    refine sum_congr rfl (fun d hd => ?_)
    obtain ⟨hI, _, _⟩ := mem_filter.mp hd
    obtain ⟨hd_lo, hd_le⟩ := mem_Ioc.mp hI
    have hd_pos : 0 < d := by omega
    have hpd_cop : p.Coprime d := hp.coprime_iff_not_dvd.mpr (fun hdvd =>
      not_le_of_gt (show d < p by omega) (Nat.le_of_dvd hd_pos hdvd))
    rw [isMultiplicative_moebius.map_mul_of_coprime hpd_cop, moebius_apply_prime hp, neg_one_mul]
  rw [hmig_val] at hS_diff
  have hopp := threshold_shift_exact_opposite X (p - 1)
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at hopp
  exact ⟨by linarith, hS_diff⟩

theorem prime_square_migration_cancels {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (L_at (p * p - 1) p - L_at (p * p - 1) (p - 1)) +
    (S_at (p * p - 1) p - S_at (p * p - 1) (p - 1)) = 0 := by
  have ⟨h1, h2⟩ := prime_square_migration_exact hp hp5
  linarith

end

end D55Dynamics
