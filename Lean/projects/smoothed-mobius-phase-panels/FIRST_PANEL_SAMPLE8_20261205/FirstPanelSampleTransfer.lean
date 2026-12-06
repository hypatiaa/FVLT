import FirstPanelDFT

/-! A stable interface from numerical disks on the 36 circle samples to the first-panel bound. -/

open scoped BigOperators Real
open Complex

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel

def candidateDFT (v : Fin 36 → ℂ) (k : Fin 36) : ℂ :=
  (36 : ℂ)⁻¹ * ∑ j : Fin 36, v j / sampleRoot ^ (j.val*k.val)

def dampedMode (h : Fin 36 → ℂ) (j : Fin 35) : ℂ :=
  (((19 / 20 : ℝ) ^ (j.val + 1)) : ℂ) * h j.succ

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

private theorem absolute_damped_bound {s : ℂ} (hs : inPanel s)
    (hm : (∑ j : Fin 35, ‖dampedMode sampleDFT j‖) ≤ (137441 / 1000000 : ℝ)) :
    ‖∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s ^ (j.val+1)‖ ≤
      (137441 / 1000000 : ℝ) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hm)
  intro j hj
  simp only [dampedMode, sampleDFT_eq_folded, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 19/20 by norm_num)]
  rw [mul_comm ((19/20 : ℝ) ^ (j.val+1))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (scaled_norm_le hs) _) (norm_nonneg _)

theorem firstPanel_reciprocal_of_dft_norms {s : ℂ} (hs : inPanel s)
    (h0 : (7255 / 10000 : ℝ) ≤ ‖sampleDFT 0‖)
    (hm : (∑ j : Fin 35, ‖dampedMode sampleDFT j‖) ≤ (137441 / 1000000 : ℝ)) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) := by
  have hu := scaled_norm_le hs
  have hr : ‖s-center‖ ≤ (27 / 100 : ℝ) := by
    rw [scaled, norm_mul, show ‖((100 / 27 : ℝ) : ℂ)‖ = 100 / 27 by simp] at hu
    linarith
  have he := norm_series_sub_folded_le (m := 36) (u := scaled s)
    (M := 50000000000) (q := q) (by positivity) (by norm_num [q]) (by norm_num [q])
    (by decide) (by linarith) panelCauchyCoeff_bound
  rw [← panelCauchyCoeff_series hr, Finset.sum_range_succ'] at he
  simp only [← Fin.sum_univ_eq_sum_range, pow_zero, mul_one] at he
  change ‖principalThree s - ((∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) +
    folded panelCauchyCoeff 0)‖ ≤ _ at he
  have hTail := absolute_damped_bound hs hm
  have hErr : (50000000000 : ℝ) * q^36 / (1-q) * (1 + (1-q^36)⁻¹) ≤ 1/10000 := by
    norm_num [q]
  have hDiff : ‖principalThree s - folded panelCauchyCoeff 0‖ ≤ (137441 / 1000000 : ℝ) + 1 / 10000 := by
    rw [show principalThree s - folded panelCauchyCoeff 0 =
      (principalThree s - ((∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) +
        folded panelCauchyCoeff 0)) + (∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) by ring]
    refine (norm_add_le _ _).trans ?_
    linarith [he.trans hErr]
  have hLower : (5879 / 10000 : ℝ) ≤ ‖principalThree s‖ := by
    have hTri := norm_sub_norm_le (folded panelCauchyCoeff 0) (principalThree s)
    rw [norm_sub_rev] at hTri
    rw [sampleDFT_eq_folded] at h0
    change (7255 / 10000 : ℝ) ≤ ‖folded panelCauchyCoeff 0‖ at h0
    linarith
  have hpos : 0 < ‖principalThree s‖ := (by norm_num : (0 : ℝ) < 5879 / 10000).trans_le hLower
  refine ⟨(mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).2, ?_⟩
  rw [norm_inv, show (10000 / 5879 : ℝ) = (5879 / 10000 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hLower

/-- A common sample error can be paid from the unused numerical slack in the cap sum. -/
theorem firstPanel_reciprocal_of_sample_disks {v : Fin 36 → ℂ} {δ : ℝ} {s : ℂ} (hs : inPanel s)
    (h : ∀ j, ‖principalThree (samplePoint j) - v j‖ ≤ δ)
    (h0 : (7255 / 10000 : ℝ) + δ ≤ ‖candidateDFT v 0‖)
    (hm : (∑ j : Fin 35, ‖dampedMode (candidateDFT v) j‖) + 35*δ ≤ (137441 / 1000000 : ℝ)) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) := by
  apply firstPanel_reciprocal_of_dft_norms hs
  · have hi := norm_sub_norm_le (candidateDFT v 0) (sampleDFT 0)
    rw [norm_sub_rev] at hi
    linarith [sampleDFT_disk h 0]
  · have hrow (j : Fin 35) : ‖dampedMode sampleDFT j‖ ≤ ‖dampedMode (candidateDFT v) j‖ + δ := by
      have hb := norm_sub_norm_le (dampedMode sampleDFT j) (dampedMode (candidateDFT v) j)
      have hp : (19 / 20 : ℝ) ^ (j.val + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hdiff : ‖dampedMode sampleDFT j - dampedMode (candidateDFT v) j‖ ≤ δ := by
        rw [dampedMode, dampedMode, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 19/20 by norm_num)]
        simpa using mul_le_mul hp (sampleDFT_disk h j.succ) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      linarith
    refine (Finset.sum_le_sum (fun j _ => hrow j)).trans ?_
    simpa [Finset.sum_add_distrib] using hm

#print axioms sampleDFT_disk
#print axioms firstPanel_reciprocal_of_sample_disks

end FVLT.PhaseAwarePanels.FirstPanel
