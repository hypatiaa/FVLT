import PanelGridBlocks

/-! Accumulate exact grid blocks and restore the half weights at the endpoints. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open scoped Real
open Complex PanelContour PanelDerivative PanelEndpoint PanelDisk

theorem gridRange_join_disk {t σ : ℝ} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    {p q : ℂ} {ε δ : ℝ}
    (hp : ‖gridRange t σ a b - p‖ ≤ ε) (hq : ‖gridRange t σ b c - q‖ ≤ δ) :
    ‖gridRange t σ a c - (p + q)‖ ≤ ε + δ := by
  have h := Finset.sum_Ico_consecutive (gridRow t σ) hab hbc
  change gridRange t σ a b + gridRange t σ b c = gridRange t σ a c at h
  rw [← h, show gridRange t σ a b + gridRange t σ b c - (p+q) =
    (gridRange t σ a b-p)+(gridRange t σ b c-q) by ring]
  exact (norm_add_le _ _).trans (add_le_add hp hq)

private theorem full_gridRange_eq (s : ℂ) :
    gridRange s.im s.re 0 1537 = ∑ n ∈ Finset.range 1537, scaledContour s ((-768 : ℝ) + n) := by
  unfold gridRange
  rw [Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro i hi
  exact gridRow_eq_scaledContour (Finset.mem_range.mp hi)

private theorem grid_endpoint_small {s : ℂ} (ht : HeightOK s.im) (hσ : -(1 / 4 : ℝ) ≤ s.re)
    (hs : |s.re| ≤ 2) {x : ℝ} (hx : |x| = 768) :
    ‖scaledContour s x‖ ≤ (1 / (2 : ℝ)^71) := by
  have h := sample_scaled_cauchy (s := s) (C := 1 / (2 : ℝ)^71) hx.le 0
  have hx' : |x / 128| = 6 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), hx]; norm_num
  simpa using h (fun _ hw => principal_integrand_endpoint_disk_bound ht hσ hs hx' hw)

theorem contourGrid_of_range_disk {s p : ℂ} (ht : HeightOK s.im)
    (hσ : -(1 / 4 : ℝ) ≤ s.re) (hs : |s.re| ≤ 2)
    (h : ‖gridRange s.im s.re 0 1537 - p‖ ≤ (1 / 10^12 : ℝ)) :
    ‖contourGrid s - (1 + I) * ((1 / 128 : ℝ) • p)‖ ≤ (2 / 10^14 : ℝ) := by
  have hn := grid_endpoint_small ht hσ hs (x := -768) (by norm_num)
  have hp := grid_endpoint_small ht hσ hs (x := 768) (by norm_num)
  have hsmall : ‖(2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768)‖ ≤ (1 / (2 : ℝ)^71) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have hends := norm_add_le (scaledContour s (-768)) (scaledContour s 768)
    linarith
  rw [contourGrid, ← full_gridRange_eq s, ← mul_sub, ← smul_sub, norm_mul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 128)]
  have hspeed : ‖(1 : ℂ) + I‖ ≤ 2 := by
    have h' := norm_add_le (1 : ℂ) I
    norm_num at h' ⊢
    exact h'
  have hs' : ‖gridRange s.im s.re 0 1537 -
    (2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768) - p‖ ≤
    (1 / 10^12 : ℝ) + 1 / (2 : ℝ)^71 := by
    rw [show gridRange s.im s.re 0 1537 -
      (2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768) - p =
      (gridRange s.im s.re 0 1537 - p) -
        (2⁻¹ : ℝ) • (scaledContour s (-768) + scaledContour s 768) by ring]
    exact (norm_sub_le _ _).trans (add_le_add h hsmall)
  calc
    _ ≤ (2 : ℝ) * ((1 / 128 : ℝ) * ((1 / 10^12 : ℝ) + 1 / (2 : ℝ)^71)) := by
      exact mul_le_mul hspeed (mul_le_mul_of_nonneg_left hs' (by norm_num)) (by positivity) (by norm_num)
    _ ≤ _ := by norm_num

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
