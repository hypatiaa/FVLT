module

public import NextPanelSampleAnchors
public import NextPanelGridModel

/-! Geometry and analytic residuals for the 36 next-height anchors. -/

@[expose] public section
noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel.Grid
open Complex PanelBatch PanelContour PanelEndpoint
open FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

theorem direct_radius (j : Fin 36) : ‖anchor j - momentCenter‖ ≤ 1 := by
  have hsq : ‖center - momentCenter‖ ^ 2 = (181 / 400 : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [center, height, momentCenter, Enclosure.sfrac, Complex.sub_re, Complex.sub_im]
  have h : ‖center - momentCenter‖ ≤ (7/10 : ℝ) := by
    nlinarith [norm_nonneg (center - momentCenter)]
  rw [show anchor j - momentCenter = (anchor j - center) + (center - momentCenter) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (anchor_radius j) h).trans (by norm_num))

theorem reflected_radius (j : Fin 36) :
    ‖reflectedAnchor j - momentCenter‖ ≤ 1 := by
  have hr : reflectedAnchor j - momentCenter = -star (anchor j - momentCenter) := by
    apply Complex.ext <;>
    simp [reflected_re, reflected_im, momentCenter, Enclosure.sfrac, Complex.sub_re,
      Complex.sub_im] <;> ring
  rw [hr, norm_neg, norm_star]
  exact direct_radius j

theorem real_offset {z : ℂ} (hl : -(1/4 : ℝ) ≤ z.re) (hu : z.re ≤ (5/4 : ℝ)) :
    |(z - momentCenter).re| ≤ (3/4 : ℝ) := by
  rw [Complex.sub_re, abs_le]
  norm_num [momentCenter, Enclosure.sfrac]
  constructor <;> linarith

theorem direct_contour_grid_error (j : Fin 36) :
    ‖Zeta.RiemannSiegel.contourIntegral (anchor j) crossing - contourGrid (anchor j)‖ <
      (8 / 10^18 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  exact contour_grid_error ⟨htl, htu⟩ (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem reflected_contour_grid_error (j : Fin 36) :
    ‖Zeta.RiemannSiegel.contourIntegral (reflectedAnchor j) crossing -
      contourGrid (reflectedAnchor j)‖ < (8 / 10^18 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  have ht : HeightOK (reflectedAnchor j).im := by
    rw [reflected_im]
    exact ⟨htl, htu⟩
  have hs : -(1/4 : ℝ) ≤ (reflectedAnchor j).re := by rw [reflected_re]; linarith
  have ha : |(reflectedAnchor j).re| ≤ 2 := by rw [reflected_re, abs_le]; constructor <;> linarith
  exact contour_grid_error ht hs ha

end FVLT.PhaseAwarePanels.NextPanel.Grid
