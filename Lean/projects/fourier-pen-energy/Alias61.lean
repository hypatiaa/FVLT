import Mathlib
open Finset
theorem oddSupportAlias (s : Finset ℕ) (f : ℕ → ℤ)
    (hs : ∀ n ∈ s, f n ≠ 0 → Odd n) :
    ∑ n ∈ s, (-1:ℤ)^n * f n = -(∑ n ∈ s, f n) := by
  rw [← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro n hn
  by_cases h : f n = 0
  · simp [h]
  · rw [(hs n hn h).neg_one_pow]
    ring
theorem signBlindError (a v : ℝ) : 2 * |v| ≤ |a - v| + |a - (-v)| := by
  calc
    _ = |(a - (-v)) - (a - v)| := by
      rw [show (a - (-v)) - (a - v) = 2 * v by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ _ := by rw [add_comm]; exact abs_sub _ _
#print axioms oddSupportAlias
#print axioms signBlindError
