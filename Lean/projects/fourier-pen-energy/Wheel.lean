import Family
open Finset Family
namespace Wheel
def dist (j : ℕ) := (j + 384) % 385
theorem kernel (j : ℕ) (hj : j < 385) :
    hidden (dist j) = 77 * (if j = 1 then 4 else
      if j = 78 ∨ j = 155 ∨ j = 232 ∨ j = 309 then -1 else 0) := by
  rw [fiveSite]
  unfold dist
  split_ifs <;> omega
def target (x : ℕ → ℤ) := 4*x 1 - x 78 - x 155 - x 232 - x 309
theorem signed (x : ℕ → ℤ) :
    ∑ j ∈ range 385, hidden (dist j) * x j = 77 * target x := by
  have e : ∀ j ∈ range 385, hidden (dist j) * x j =
      (if j = 1 then 308 * x 1 else 0) -
      (if j = 78 then 77 * x 78 else 0) -
      (if j = 155 then 77 * x 155 else 0) -
      (if j = 232 then 77 * x 232 else 0) -
      (if j = 309 then 77 * x 309 else 0) := by
    intro j hj
    rw [kernel j (mem_range.mp hj)]
    split_ifs <;> first | omega | (subst j; ring)
  rw [sum_congr rfl e]
  simp only [sum_sub_distrib, sum_ite_eq', mem_range, target]
  norm_num
  ring
end Wheel
#print axioms Wheel.signed
