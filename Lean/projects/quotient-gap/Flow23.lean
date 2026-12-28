import Mathlib

namespace Flow23

theorem single_step (a b l m h : ℤ) (x : l-m = 0 ∨ l-m = 1)
    (y : m-h = 0 ∨ m-h = 1) :
    (a+(l-m))^2 - 4*(b+(m-h))^2 - (a^2-4*b^2) =
    (2*a+1)*l - (2*a+1+4*(2*b+1))*m + 4*(2*b+1)*h := by
  have r : (l-m)^2 = l-m := by rcases x with x|x <;> rw [x] <;> norm_num
  have s : (m-h)^2 = m-h := by rcases y with y|y <;> rw [y] <;> norm_num
  linear_combination r - 4*s

theorem crossing (a b l m h L M H : ℤ)
    (x : l-m = 0 ∨ l-m = 1) (y : m-h = 0 ∨ m-h = 1)
    (X : L-M = 0 ∨ L-M = 1) (Y : M-H = 0 ∨ M-H = 1) :
    (a+(L-M))^2 - 4*(b+(M-H))^2 - ((a+(l-m))^2 - 4*(b+(m-h))^2) =
    (2*a+1)*(L-l) - (2*a+1+4*(2*b+1))*(M-m) + 4*(2*b+1)*(H-h) := by
  linear_combination single_step a b L M H X Y - single_step a b l m h x y

theorem collect (rows : Finset ℕ) (k : ℕ) (F : ℕ → ℕ → ℤ)
    (start : ∀ d ∈ rows, F d 0 = 0) :
    ∑ e ∈ Finset.range k, ∑ d ∈ rows, (F d (e+1) - F d e) =
    ∑ d ∈ rows, F d k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.sum_range_sub, start d hd, sub_zero]

end Flow23

#print axioms Flow23.single_step
#print axioms Flow23.crossing
#print axioms Flow23.collect
