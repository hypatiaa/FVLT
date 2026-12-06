import NextPanelDFT

/-! A stable interface from numerical disks on the 36 circle samples to the first-panel bound. -/

open scoped BigOperators Real
open Complex

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel

def candidateDFT (v : Fin 36 → ℂ) (k : Fin 36) : ℂ :=
  (36 : ℂ)⁻¹ * ∑ j : Fin 36, v j / sampleRoot ^ (j.val*k.val)

def dampedMode (h : Fin 36 → ℂ) (j : Fin 35) : ℂ :=
  (((63 / 50 : ℝ) ^ (j.val + 1)) : ℂ) * h j.succ

theorem sampleDFT_disk {v : Fin 36 → ℂ} {δ : ℝ}
    (h : ∀ j, ‖principalThree (samplePoint j) - v j‖ ≤ δ) (k : Fin 36) :
    ‖sampleDFT k - candidateDFT v k‖ ≤ δ := by
  rw [sampleDFT, candidateDFT, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have hu : ‖sampleRoot‖ = 1 := by
    rw [sampleRoot, Complex.norm_exp]
    have hh : ((2 * π * I / 36 : ℂ)).re = 0 := by
      norm_num [Complex.div_re, Complex.mul_re, Complex.mul_im]
    rw [hh, Real.exp_zero]
  have ht : ‖∑ j : Fin 36,
      (principalThree (samplePoint j) / sampleRoot ^ (j.val*k.val) -
      v j / sampleRoot ^ (j.val*k.val))‖ ≤ (36 : ℝ) * δ := by
    refine (norm_sum_le _ _).trans ?_
    simp_rw [← sub_div, norm_div, norm_pow, hu, one_pow, div_one]
    simpa using Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 36))) => h j)
  calc
    _ ≤ ‖(36 : ℂ)⁻¹‖ * ((36 : ℝ) * δ) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = _ := by norm_num [norm_inv]; ring

end FVLT.PhaseAwarePanels.NextPanel
