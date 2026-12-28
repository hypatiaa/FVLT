import EnergyDoubling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Real EnergyDoubling
theorem actual_half_tick :
    cos (7 * π / 12) = -cos (5 * π / 12) ∧
    weightedDefect 1 (-1) (cos (5 * π / 12)) = -4 * √3 ∧
    weightedDefect (-2) (-1) (cos (5 * π / 12)) = 8 * √3 ∧
    -4 * √3 ≠ 0 := by
  have h : cos (5 * π / 12) ^ 2 = (2 - √3) / 4 := by
    have e := Real.cos_two_mul (5 * π / 12)
    rw [show 2 * (5 * π / 12) = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six] at e
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 7 * π / 12 = π - 5 * π / 12 by ring, Real.cos_pi_sub]
  · rw [weightedDefect_eq, h]
    ring
  · rw [weightedDefect_eq, h]
    ring
  · have hp := Real.sqrt_pos_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
#print axioms actual_half_tick
