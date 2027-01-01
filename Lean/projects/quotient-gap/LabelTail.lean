import Mathlib
namespace LabelTail

theorem childMask (a d y H : ℝ) (hd : 0 < d) :
    (y < d*a ∧ d*a ≤ y+H) ↔ (y/d < a ∧ a ≤ y/d + H/d) := by
  rw [← add_div, div_lt_iff₀ hd, le_div_iff₀ hd, mul_comm a d]

theorem endpoint (p q H : ℝ) (hp : 0 < p) (hq : 0 < q) (h : H < p*q) :
    H/p/q < 1 := by rw [div_lt_iff₀ hq, one_mul, div_lt_iff₀ hp, mul_comm q p]; exact h

theorem tailCount (v M z : ℝ) (hm : 0 < M) (hz : M ≤ z) (h : v ≤ Real.log (z/M)) :
    M*v ≤ 2*Real.sqrt M * Real.sqrt z := by
  have k : 0 < z/M := div_pos (hm.trans_le hz) hm
  have a := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 k)
  rw [Real.log_sqrt k.le] at a
  have b : v ≤ 2 * Real.sqrt (z/M) := by linarith
  calc
    _ ≤ M*(2 * Real.sqrt (z/M)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_div (by linarith : 0 ≤ z)]
      have t := Real.sq_sqrt hm.le
      field_simp
      rw [t, mul_comm]

theorem triple (s b c : ℝ) :
    s*(s^2-b) - 2*(s*b-c) = s^3 - 3*s*b + 2*c := by ring

theorem fourth (s b c d : ℝ) :
    s*(s^3-3*s*b+2*c)-3*(b*(s^2-b)-2*c*s+2*d) =
    s^4-6*b*s^2+3*b^2+8*c*s-6*d := by ring

theorem reverse (m t x : ℝ) : (-m)*t*x = -(m*t*x) := by ring

theorem budget : Real.log (8/7) < 134/1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 8/7)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 134/1000) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem ratio (s g : ℝ) (a : 96/100 ≤ s)
    (h : s^2 ≤ g + (104/100)^2 * Real.log (8/7)) :
    84/100*s^2 ≤ g := by
  nlinarith [budget, sq_nonneg (s-96/100)]

theorem positive (s g : ℝ) (a : 96/100 ≤ s)
    (h : s^2 ≤ g + (104/100)^2 * Real.log (8/7)) :
    (73/625)*s^4 ≤ 3*g^2-2*s^4 := by
  have t := ratio s g a h
  have k : (84/100*s^2)^2 ≤ g^2 := by gcongr
  nlinarith
end LabelTail

#print axioms LabelTail.childMask
#print axioms LabelTail.endpoint
#print axioms LabelTail.tailCount
#print axioms LabelTail.triple
#print axioms LabelTail.fourth
#print axioms LabelTail.reverse
#print axioms LabelTail.budget
#print axioms LabelTail.ratio
#print axioms LabelTail.positive
