import Sample8Anchor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Order the first nine points against the boundary `Re s = 1`. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open Complex

private theorem sample_re (j : Fin 36) :
    (samplePoint j).re = 19 / 20 + (27 / 100) * Real.cos (Real.pi * j.val / 18) := by
  unfold samplePoint center
  rw [show (2 : ℂ) * (Real.pi : ℂ) * I * (j.val : ℂ) / 36 =
    ((Real.pi * j.val / 18 : ℝ) : ℂ) * I by push_cast; ring]
  norm_num [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.exp_re]

/-- All row indices before 8 are strictly to the right of `Re s = 1`. -/
theorem earlier_samples_re_gt_one (j : Fin 36) (hj : j.val < 8) : 1 < (samplePoint j).re := by
  let x : ℝ := Real.pi * j.val / 18
  have hn : (j.val : ℝ) ≤ 7 := by exact_mod_cast (show j.val ≤ 7 by omega)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x ≤ 5 / 4 := by
    dsimp [x]
    have hp : Real.pi * (j.val : ℝ) ≤ Real.pi * 7 :=
      mul_le_mul_of_nonneg_left hn Real.pi_pos.le
    nlinarith [Real.pi_lt_d6]
  have hs : x^2 ≤ (5 / 4 : ℝ)^2 := by
    gcongr
  have hc := Real.one_sub_sq_div_two_le_cos (x := x)
  rw [sample_re]
  change 1 < 19 / 20 + (27 / 100) * Real.cos x
  linarith

theorem first_sample_below_one :
    actual.re < 1 ∧ ∀ j : Fin 36, j.val < 8 → 1 < (samplePoint j).re :=
  ⟨actual_re_lt_one, earlier_samples_re_gt_one⟩

#print axioms first_sample_below_one

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
