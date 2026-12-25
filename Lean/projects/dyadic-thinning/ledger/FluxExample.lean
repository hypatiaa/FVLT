import FluxDirection
namespace SignedBalance.Example22
def v : V := ![-28, -10, 18, -36, -2, -30, 52, -14, -2, 6, 20, -7, 31, 20, 16, 48, -16, 42, 34, 13, 65, 84, 27, 16, 6, 25, 51, 33, -149, -23, 47, -21, -18, -2, 13, -118]
def m : V := ![34, 23, -23, 25, -10, 11, -24, 0, 14, 10, -26, 31, -20, 1, -5, -13, 18, 3, -5, 16, -13, 3, -5, 1, -3, 17, -15, -10, 22, -3, -21, 6, 12, -4, -9, 22]
def a : V := ![-3, -1, 0, 0, 2, -1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 3, -4, -1, -1, 0, -4, 3, 0, -1, -2, -7, 5, -10, 1, 4, 2, 3, 0, 1, 3, -3]
def d : V := ![0, -1, 0, 1, -1, -2, 3, 1, 1, -1, 4, -9, 1, 1, 2, -3, 1, -3, 2, -6, 4, -2, 3, -2, -15, 4, 0, -2, -4, 8, -1, 8, -2, -4, 7, 6]

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
theorem measured :
    E v = 70481 ∧ E (v+m) ≤ 224^2 ∧ E (a-d) ≤ 31^2 ∧
    mixed m a d = 26 ∧ E (v+(m+a-d)) = 51802 := by decide
theorem separation :
    ¬ (mag v + K m a d ≤ Real.sqrt 67171) ∧
    mag (v+m) + mag (a-d) ≤ Real.sqrt 67171 := by
  obtain ⟨e,x,y,_,_⟩ := measured
  constructor
  · intro h
    have t := noRecovery v m a d 67171 (by simpa using h)
    omega
  · have b : mag (v+m) ≤ 224 := by
      apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 224)).mpr
      exact_mod_cast x
    have c : mag (a-d) ≤ 31 := by
      apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 31)).mpr
      exact_mod_cast y
    exact (add_le_add b c).trans (Real.le_sqrt_of_sq_le (by norm_num))
#print axioms measured
#print axioms separation
end SignedBalance.Example22
