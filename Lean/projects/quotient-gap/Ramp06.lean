import Mathlib
open Finset
namespace Ramp06

theorem ramp_count (d e K H : ℕ) (hd : d ≤ K) (he : e ≤ K) :
    ((range (H+1)).filter fun a => max d e + a ≤ K).card =
    min (H+1) (K - max d e + 1) := by
  have h : ((range (H+1)).filter fun a => max d e + a ≤ K) =
      range (min (H+1) (K - max d e + 1)) := by
    ext a
    simp only [mem_filter, mem_range]
    omega
  rw [h, card_range]

theorem common_core (d e K H : ℕ) (h : max d e + H ≤ K) :
    ((range (H+1)).filter fun a => max d e + a ≤ K).card = H+1 := by
  rw [ramp_count d e K H (by omega) (by omega)]
  omega

theorem moving_row (F : ℕ → ℕ → ℤ) (D E : ℕ)
    (zero : (∑ j ∈ range E, F D j) = 0) :
    (∑ i ∈ range (D+1), ∑ j ∈ range E, F i j) =
    (∑ i ∈ range D, ∑ j ∈ range E, F i j) := by
  rw [sum_range_succ, zero, add_zero]

theorem reciprocal_step (F : ℕ → ℕ → ℤ) (D E B : ℕ)
    (hle : B ≤ E)
    (row : (∑ j ∈ range E, F D j) = 0)
    (cols : ∀ j ∈ Ico B E, (∑ i ∈ range (D+1), F i j) = 0) :
    (∑ i ∈ range (D+1), ∑ j ∈ range B, F i j) =
    (∑ i ∈ range D, ∑ j ∈ range E, F i j) := by
  rw [← moving_row F D E row, sum_comm, sum_comm (s := range (D+1))]
  have hz : (∑ j ∈ Ico B E, ∑ i ∈ range (D+1), F i j) = 0 := sum_eq_zero cols
  have h := sum_range_add_sum_Ico (fun j => ∑ i ∈ range (D+1), F i j) hle
  rw [hz, add_zero] at h
  exact h

theorem rectangle_visits (X d e L U : ℕ) (he : 0 < e) :
    ((Ico L U).filter fun D => d ≤ D ∧ e ≤ X/(D+1)).card =
    min U (X/e) - max L d := by
  have h : ((Ico L U).filter fun D => d ≤ D ∧ e ≤ X/(D+1)) =
      Ico (max L d) (min U (X/e)) := by
    ext D
    simp only [mem_filter, mem_Ico, Nat.le_div_iff_mul_le (Nat.succ_pos D)]
    rw [show e*(D+1) ≤ X ↔ D < X/e by
      rw [mul_comm, ← Nat.le_div_iff_mul_le he]
      omega]
    omega
  rw [h, Nat.card_Ico]

#print axioms rectangle_visits
#print axioms ramp_count
#print axioms common_core
#print axioms moving_row
#print axioms reciprocal_step
end Ramp06
