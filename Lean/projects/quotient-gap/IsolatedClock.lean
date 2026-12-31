import Mathlib

namespace IsolatedClock

theorem corner (n a b : ℝ) (hn : 0 < n) (ha : n < a) (la : 8*a ≤ 9*n)
    (hb : 13*n < 8*b) (ub : b^2 ≤ 3*n^2) :
    3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2 ∧ 2*a-b < n ∧ 2*n < 2*b-a := by
  have h : 4*b < 7*n := by
    nlinarith [sq_nonneg (4*b-7*n), mul_pos hn (show 0 < b by linarith)]
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < b by linarith),
      mul_pos hn (sub_pos.mpr hb)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr la) (show 0 ≤ b by linarith),
      mul_pos hn (sub_pos.mpr h)]

theorem rectangle {ι : Type} (A B : Finset ι) (w : ι → ℝ) (K : ι → ι → ℝ)
    (hit : ∀ a ∈ A, ∀ b ∈ B, K a b = 2) :
    (∑ a ∈ A, ∑ b ∈ B, w a*w b*K a b) = (∑ a ∈ A, w a)*(∑ b ∈ B, w b)*2 := by
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hit a ha b hb]

theorem staircase (m : ℕ) (P : ℕ → ℝ) (x y : ℝ) (last : P m = x*y) :
    (P 0 - x*y/3) + (∑ j ∈ Finset.range m, (P (j+1)-P j)) = 2*x*y/3 := by
  rw [Finset.sum_range_sub P, last]
  ring

theorem reinforce (m : ℕ) (P : ℕ → ℝ) (x y : ℝ) (last : P m = x*y) :
    2*((P 0 - x*y/3) + (∑ j ∈ Finset.range m, (P (j+1)-P j))) = 4*x*y/3 := by
  rw [staircase m P x y last]
  ring

theorem both (x y : ℝ) : 2*(4*x*y/3+2*x*y/3) = 4*x*y := by
  ring

end IsolatedClock
#print axioms IsolatedClock.corner
#print axioms IsolatedClock.rectangle
#print axioms IsolatedClock.staircase
#print axioms IsolatedClock.reinforce
#print axioms IsolatedClock.both
