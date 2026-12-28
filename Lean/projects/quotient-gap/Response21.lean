import Mathlib

namespace Response21

theorem adjacent_response (r a b c d : ℤ) :
    (r + a + d)^2 - (r + b + c)^2 =
      ((a-b)-(c-d))*(2*r+a+b+c+d) := by ring

theorem threshold_response (u a b : ℤ) (ha : 2 ≤ a) (hb : a+1 ≤ b) :
    (if a ≤ |u+1| ∧ |u+1| ≤ b then (1:ℤ) else 0) -
    (if a ≤ |u-1| ∧ |u-1| ≤ b then (1:ℤ) else 0) =
    (if 0 ≤ u then (1:ℤ) else -1) *
    ((if |u| = a-1 ∨ |u| = a then (1:ℤ) else 0) -
     (if |u| = b ∨ |u| = b+1 then (1:ℤ) else 0)) := by
  by_cases h : 0 ≤ u <;> simp only [h, ↓reduceIte, one_mul, neg_one_mul, abs_eq_max_neg] <;> split_ifs <;> omega

theorem reinforcement (u : ℤ) (h : |u| = 32 ∨ |u| = 33) :
    let diff := fun (a b : ℤ) =>
      (if a ≤ |u+1| ∧ |u+1| ≤ b then (1:ℤ) else 0) -
      (if a ≤ |u-1| ∧ |u-1| ≤ b then (1:ℤ) else 0)
    diff 17 32 = -diff 33 64 ∧ |diff 17 32 - 4*diff 33 64| = 5 := by
  intro diff
  dsimp [diff]
  rw [threshold_response u 17 32 (by decide) (by decide),
      threshold_response u 33 64 (by decide) (by decide)]
  rcases h with h|h <;> rw [h] <;> split_ifs <;> norm_num <;> omega

end Response21

#print axioms Response21.adjacent_response
#print axioms Response21.threshold_response
#print axioms Response21.reinforcement
