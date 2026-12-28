import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped Classical

namespace D56Coupling

noncomputable section

/-- Squarefree coprime-6 Möbius weight (upper-endpoint arrival). -/
def arrival (n : ℕ) : ℤ :=
  if Squarefree n ∧ n.Coprime 6 then moebius n else 0

/-- Lower-endpoint departure weight at step `n`: active only when `2 ∣ n`. -/
def departure (n : ℕ) : ℤ :=
  if 2 ∣ n then arrival (n / 2) else 0

/-- Möbius restricted to `3 ∤ n`. -/
def cut3 (n : ℕ) : ℤ :=
  if 3 ∣ n then 0 else moebius n

def band (X : ℕ) : Finset ℕ :=
  (Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6)

def V (X : ℕ) : ℤ := ∑ n ∈ band X, moebius n
def M6 (X : ℕ) : ℤ := ∑ n ∈ (Ioc 0 X).filter (fun n => Squarefree n ∧ n.Coprime 6), moebius n
def M (X : ℕ) : ℤ := ∑ n ∈ Ioc 0 X, moebius n

/-! ## 1. Pointwise Parity Disjointness (Zero Pointwise Coupling) -/

lemma arrival_eq_zero_of_two_dvd {n : ℕ} (h2 : 2 ∣ n) : arrival n = 0 := by
  unfold arrival
  have hnc : ¬ n.Coprime 6 := by
    intro hc
    have hg : 2 ∣ Nat.gcd n 6 := Nat.dvd_gcd h2 (by decide)
    rw [hc.gcd_eq_one] at hg
    omega
  simp [hnc]

/-- Upper arrivals and lower departures have disjoint parity support: `A(n) * D(n) = 0` for all `n`. -/
theorem arrival_mul_departure_eq_zero (n : ℕ) : arrival n * departure n = 0 := by
  by_cases h2 : 2 ∣ n
  · rw [arrival_eq_zero_of_two_dvd h2, zero_mul]
  · unfold departure
    simp [h2]

/-- Exact pointwise energy additivity: `(A(n) - D(n))² = A(n)² + D(n)²`. -/
theorem step_sq_eq_arrival_sq_add_departure_sq (n : ℕ) :
    (arrival n - departure n) ^ 2 = (arrival n) ^ 2 + (departure n) ^ 2 := by
  have h0 := arrival_mul_departure_eq_zero n
  nlinarith

lemma moebius_mul_prime (p n : ℕ) (hp : p.Prime) :
    moebius (p * n) = if p ∣ n then 0 else -moebius n := by
  by_cases hd : p ∣ n
  · have hnsq : ¬ Squarefree (p * n) := by
      intro hs
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p (mul_dvd_mul_left p hd)))
    simp [hd, moebius_eq_zero_of_not_squarefree hnsq]
  · rw [isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hd),
        moebius_apply_prime hp]
    simp [hd]

lemma arrival_eq_ite_cut3 (n : ℕ) : arrival n = if 2 ∣ n then 0 else cut3 n := by
  have he : n.Coprime 6 ↔ ¬ 2 ∣ n ∧ ¬ 3 ∣ n := by
    rw [show (6 : ℕ) = 2 * 3 by decide, Nat.coprime_mul_iff_right,
        Nat.coprime_comm (m := 2), Nat.coprime_comm (m := 3),
        Nat.prime_two.coprime_iff_not_dvd, Nat.prime_three.coprime_iff_not_dvd]
  by_cases hs : Squarefree n
  · simp only [arrival, he, hs, true_and, cut3]
    split_ifs <;> simp_all
  · simp [arrival, hs, cut3, moebius_eq_zero_of_not_squarefree hs]

/-- Exact single-step identity: `arrival n - departure n = cut3 n`. -/
theorem arrival_sub_departure_eq_cut3 (n : ℕ) : arrival n - departure n = cut3 n := by
  unfold departure
  rw [arrival_eq_ite_cut3 n]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    simp only [dvd_mul_right, ite_true, zero_sub]
    rw [Nat.mul_div_cancel_left m (by decide : 0 < 2), arrival_eq_ite_cut3 m]
    have h3 : 3 ∣ 2 * m ↔ 3 ∣ m := by rw [Nat.prime_three.dvd_mul]; simp
    unfold cut3
    rw [moebius_mul_prime 2 m Nat.prime_two]
    simp only [h3]
    split_ifs <;> simp_all
  · simp [h2]

/-! ## 2. Block-Level Signed Covariance Identity & Cauchy–Schwarz Limitation -/

/-- Exact mesoscopic L² energy / signed-covariance identity over `K` disjoint blocks. -/
theorem block_energy_covariance_identity (K : ℕ) (dA dD : ℕ → ℤ) :
    ∑ j ∈ range K, (dA j - dD j) ^ 2 =
      (∑ j ∈ range K, (dA j) ^ 2) + (∑ j ∈ range K, (dD j) ^ 2) -
      2 * (∑ j ∈ range K, dA j * dD j) := by
  have h1 : ∀ j, (dA j - dD j) ^ 2 = (dA j) ^ 2 + (dD j) ^ 2 - 2 * (dA j * dD j) := fun j => by ring
  simp_rw [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum]

/-- Exact discrete Cauchy–Schwarz limitation: for any `K` block increments `dV_j`,
`(∑ dV_j)² ≤ K * ∑ dV_j²`. Thus local `O(X)` block energy yields only `O(X / √H)` unless
`H ≈ X` (long-range cross-interval cancellation). -/
theorem interval_cauchy_schwarz_bound (K : ℕ) (dV : ℕ → ℤ) :
    (∑ j ∈ range K, dV j) ^ 2 ≤ (K : ℤ) * ∑ j ∈ range K, (dV j) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ range K, ∑ j ∈ range K, (dV i - dV j) ^ 2 :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ i ∈ range K, ∑ j ∈ range K, (dV i - dV j) ^ 2 =
      2 * ((K : ℤ) * ∑ j ∈ range K, (dV j) ^ 2 - (∑ j ∈ range K, dV j) ^ 2) := by
    have hsq : ∀ i j, (dV i - dV j) ^ 2 = (dV i) ^ 2 + (dV j) ^ 2 - 2 * (dV i * dV j) :=
      fun _ _ => by ring
    simp_rw [hsq, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
             ← mul_sum, ← sum_mul]
    ring
  linarith

/-! ## 3. Macroscopic Aligned vs. Sign-Flipped Parallelogram & Exact `M_6` / `M` Bridges -/

/-- Exact parallelogram identity linking aligned `V = M6(X) - M6(X/2)` and sign-flipped
control `V_+ = M6(X) + M6(X/2)`. -/
theorem aligned_signflip_parallelogram (a b : ℤ) :
    (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
  ring

theorem V_eq_M6_sub_M6_half (X : ℕ) : V X = M6 X - M6 (X / 2) := by
  unfold V M6 band
  have hunion : (Ioc 0 X).filter (fun n => Squarefree n ∧ n.Coprime 6) =
      (Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6) ∪
      (Ioc 0 (X / 2)).filter (fun n => Squarefree n ∧ n.Coprime 6) := by
    ext n
    simp only [mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, hX⟩, hp⟩
      by_cases h : X / 2 < n
      · exact Or.inl ⟨⟨h, hX⟩, hp⟩
      · exact Or.inr ⟨⟨h0, by omega⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by omega, h2⟩, hp⟩
      · exact ⟨⟨h1, by omega⟩, hp⟩
  have hdisj : Disjoint
      ((Ioc (X / 2) X).filter (fun n => Squarefree n ∧ n.Coprime 6))
      ((Ioc 0 (X / 2)).filter (fun n => Squarefree n ∧ n.Coprime 6)) := by
    refine disjoint_left.mpr (fun n h1 h2 => ?_)
    have := (mem_Ioc.mp (mem_filter.mp h1).1).1
    have := (mem_Ioc.mp (mem_filter.mp h2).1).2
    omega
  rw [hunion, sum_union hdisj]
  ring

end

end D56Coupling
