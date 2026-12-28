import Mathlib
open Finset
namespace Magnitude
theorem parity (I : Finset ℕ) (w x : ℕ → ℤ) :
    (∑ j ∈ I, w j * x j) % 2 = (∑ j ∈ I, |w j| * |x j|) % 2 := by
  suffices h : ∀ t : Finset ℕ, (∑ j ∈ t, w j * x j) % 2 =
      (∑ j ∈ t, |w j| * |x j|) % 2 from h I
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, ← abs_mul]
    rcases le_total 0 (w j * x j) with h | h
    · rw [abs_of_nonneg h]
      omega
    · rw [abs_of_nonpos h]
      omega
theorem pairedLoss (forecast hidden : ℝ) :
    (|forecast - hidden| + |forecast - (-hidden)|) / 2 =
    |hidden| + max 0 (|forecast| - |hidden|) := by
  rw [abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_def]; split_ifs <;> linarith
end Magnitude
#print axioms Magnitude.parity
#print axioms Magnitude.pairedLoss
