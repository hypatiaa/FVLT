import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace D59Energy

/-! ## 1. Exact Three-Norm / Cross-Order Energy Decomposition -/

/-- Exact quadratic decomposition separating zero-frequency energy `(∑ H_m)²` into
diagonal order energy `∑ H_m²` plus cross-order energy `∑_{m₁ ≠ m₂} H_{m₁} H_{m₂}`. -/
theorem zero_energy_eq_diag_add_cross (I : Finset ℕ) (H : ℕ → ℤ) :
    (∑ m ∈ I, H m) ^ 2 =
      (∑ m ∈ I, (H m) ^ 2) + ∑ m₁ ∈ I, ∑ m₂ ∈ I.erase m₁, H m₁ * H m₂ := by
  rw [sq, sum_mul_sum]
  have hsplit : ∀ m₁ ∈ I, ∑ m₂ ∈ I, H m₁ * H m₂ =
      (H m₁) ^ 2 + ∑ m₂ ∈ I.erase m₁, H m₁ * H m₂ := by
    intro m₁ hm₁
    rw [← add_sum_erase I (fun m₂ => H m₁ * H m₂) hm₁, sq]
  rw [sum_congr rfl hsplit, sum_add_distrib]

/-- For integer order sums `H_m ∈ ℤ`, diagonal L² energy dominates L¹ unsigned mass:
`∑ |H_m| ≤ ∑ H_m²`. -/
theorem diag_energy_ge_L1 (I : Finset ℕ) (H : ℕ → ℤ) :
    (∑ m ∈ I, |H m|) ≤ ∑ m ∈ I, (H m) ^ 2 := by
  refine sum_le_sum (fun m _ => ?_)
  have hsq : (H m) ^ 2 = |H m| * |H m| := by rw [sq, abs_mul_abs_self]
  rw [hsq]
  rcases eq_or_lt_of_le (abs_nonneg (H m)) with h0 | hpos
  · rw [← h0]; simp
  · have h1 : 1 ≤ |H m| := by omega
    nlinarith

/-- Any subset `S ⊆ I` of singleton orders with `|H_m| = 1` (e.g., band primes for `y ≤ X/2`)
forces `|S| ≤ ∑ |H_m| ≤ ∑ H_m²`. -/
theorem diag_energy_ge_singletons (I S : Finset ℕ) (H : ℕ → ℤ)
    (hS : S ⊆ I) (hsing : ∀ m ∈ S, |H m| = 1) :
    (S.card : ℤ) ≤ ∑ m ∈ I, |H m| ∧ (∑ m ∈ I, |H m|) ≤ ∑ m ∈ I, (H m) ^ 2 := by
  refine ⟨?_, diag_energy_ge_L1 I H⟩
  calc (S.card : ℤ)
      = ∑ _m ∈ S, (1 : ℤ) := by simp
    _ = ∑ m ∈ S, |H m| := sum_congr rfl (fun m hm => (hsing m hm).symm)
    _ ≤ ∑ m ∈ I, |H m| := sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => abs_nonneg _)

/-- Single-order quadratic floor: any distinguished order `m₀ ∈ I` (such as the smooth order `m₀ = 1`)
forces `H(m₀)² ≤ ∑_{m ∈ I} H(m)²`. -/
theorem diag_energy_ge_single_order_sq {I : Finset ℕ} {m₀ : ℕ} (H : ℕ → ℤ) (hm₀ : m₀ ∈ I) :
    (H m₀) ^ 2 ≤ ∑ m ∈ I, (H m) ^ 2 := by
  exact single_le_sum (fun m _ => sq_nonneg (H m)) hm₀

/-- Cauchy–Schwarz ceiling on zero-frequency energy from diagonal order energy:
`(∑_{m ∈ I} H_m)² ≤ |I| * ∑_{m ∈ I} H_m²`. -/
theorem order_cauchy_schwarz_ceiling (I : Finset ℕ) (H : ℕ → ℤ) :
    (∑ m ∈ I, H m) ^ 2 ≤ (I.card : ℤ) * ∑ m ∈ I, (H m) ^ 2 := by
  have hnonneg : 0 ≤ ∑ m₁ ∈ I, ∑ m₂ ∈ I, (H m₁ - H m₂) ^ 2 :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ m₁ ∈ I, ∑ m₂ ∈ I, (H m₁ - H m₂) ^ 2 =
      2 * ((I.card : ℤ) * ∑ m ∈ I, (H m) ^ 2 - (∑ m ∈ I, H m) ^ 2) := by
    have hsq : ∀ m₁ m₂, (H m₁ - H m₂) ^ 2 = (H m₁) ^ 2 + (H m₂) ^ 2 - 2 * (H m₁ * H m₂) :=
      fun _ _ => by ring
    simp_rw [hsq, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
             ← mul_sum, ← sum_mul]
    ring
  linarith

/-! ## 2. Exact Lagrange / Robin Cauchy–Schwarz Dimension-Loss Identity -/

/-- Exact Lagrange identity exposing the orthogonal-complement dimension loss in `Robin58.budget`:
`(∑ c_d²)(∑ f_d²) - (∑ c_d f_d)² = (1/2) ∑_{d₁, d₂} (c_{d₁} f_{d₂} - c_{d₂} f_{d₁})² ≥ 0`.
Tightness holds iff `f_d` is proportional to `c_d = μ(d)/√d` across the entire `2^ω(B)` divisor index. -/
theorem robin_cauchy_schwarz_deficit (D : Finset ℕ) (c f : ℕ → ℝ) :
    2 * ((∑ d ∈ D, (c d) ^ 2) * (∑ d ∈ D, (f d) ^ 2) - (∑ d ∈ D, c d * f d) ^ 2) =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, (c d₁ * f d₂ - c d₂ * f d₁) ^ 2 := by
  have hsq : ∀ d₁ d₂, (c d₁ * f d₂ - c d₂ * f d₁) ^ 2 =
      (c d₁) ^ 2 * (f d₂) ^ 2 + (c d₂) ^ 2 * (f d₁) ^ 2 - 2 * ((c d₁ * f d₁) * (c d₂ * f d₂)) :=
    fun _ _ => by ring
  simp_rw [hsq, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [← mul_sum]
  ring

end D59Energy
