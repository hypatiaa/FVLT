import PanelGridPoints00
import PanelGridPoints01
import PanelGridPoints02
import PanelGridPoints03
import PanelGridPoints04
import PanelGridPoints05

import Mathlib.Tactic.FinCases

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex PanelBatch PanelContour PanelEndpoint

private theorem direct_radius (j : Fin 36) : ‖anchor j - momentCenter‖ ≤ (3/4 : ℝ) := by
  have h : ‖center - momentCenter‖ ≤ (9/20 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [center, height, momentCenter, Enclosure.sfrac, Complex.sub_re, Complex.sub_im]
  rw [show anchor j - momentCenter = (anchor j - center) + (center - momentCenter) by ring]
  exact (norm_add_le _ _).trans ((add_le_add (anchor_radius j) h).trans (by norm_num))

private theorem reflected_radius (j : Fin 36) :
    ‖reflectedAnchor j - momentCenter‖ ≤ (3/4 : ℝ) := by
  have hr : reflectedAnchor j - momentCenter = -star (anchor j - momentCenter) := by
    apply Complex.ext <;>
    simp [reflected_re, reflected_im, momentCenter, Enclosure.sfrac, Complex.sub_re,
      Complex.sub_im] <;> ring
  rw [hr, norm_neg, norm_star]
  exact direct_radius j

private theorem direct_numeric (j : Fin 36) :
    ‖approxGridModel (anchor j - momentCenter) - rawGridCenter (directGridCenter j)‖ ≤
      (1 / 10^14 : ℝ) := by
  fin_cases j
  · exact directNumeric0
  · exact directNumeric1
  · exact directNumeric2
  · exact directNumeric3
  · exact directNumeric4
  · exact directNumeric5
  · exact directNumeric6
  · exact directNumeric7
  · exact directNumeric8
  · exact directNumeric9
  · exact directNumeric10
  · exact directNumeric11
  · exact directNumeric12
  · exact directNumeric13
  · exact directNumeric14
  · exact directNumeric15
  · exact directNumeric16
  · exact directNumeric17
  · exact directNumeric18
  · exact directNumeric19
  · exact directNumeric20
  · exact directNumeric21
  · exact directNumeric22
  · exact directNumeric23
  · exact directNumeric24
  · exact directNumeric25
  · exact directNumeric26
  · exact directNumeric27
  · exact directNumeric28
  · exact directNumeric29
  · exact directNumeric30
  · exact directNumeric31
  · exact directNumeric32
  · exact directNumeric33
  · exact directNumeric34
  · exact directNumeric35

private theorem reflected_numeric (j : Fin 36) :
    ‖approxGridModel (reflectedAnchor j - momentCenter) - rawGridCenter (reflectedGridCenter j)‖ ≤
      (1 / 10^14 : ℝ) := by
  fin_cases j
  · exact reflectedNumeric0
  · exact reflectedNumeric1
  · exact reflectedNumeric2
  · exact reflectedNumeric3
  · exact reflectedNumeric4
  · exact reflectedNumeric5
  · exact reflectedNumeric6
  · exact reflectedNumeric7
  · exact reflectedNumeric8
  · exact reflectedNumeric9
  · exact reflectedNumeric10
  · exact reflectedNumeric11
  · exact reflectedNumeric12
  · exact reflectedNumeric13
  · exact reflectedNumeric14
  · exact reflectedNumeric15
  · exact reflectedNumeric16
  · exact reflectedNumeric17
  · exact reflectedNumeric18
  · exact reflectedNumeric19
  · exact reflectedNumeric20
  · exact reflectedNumeric21
  · exact reflectedNumeric22
  · exact reflectedNumeric23
  · exact reflectedNumeric24
  · exact reflectedNumeric25
  · exact reflectedNumeric26
  · exact reflectedNumeric27
  · exact reflectedNumeric28
  · exact reflectedNumeric29
  · exact reflectedNumeric30
  · exact reflectedNumeric31
  · exact reflectedNumeric32
  · exact reflectedNumeric33
  · exact reflectedNumeric34
  · exact reflectedNumeric35


/-- The 36 exact direct quadratures lie in the disks at the independent reference centers. -/
theorem direct_grid_disk (j : Fin 36) :
    ‖contourGrid (anchor j) - directGridCenter j‖ ≤ (2 / 10^14 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  exact grid_disk_of_model ⟨htl, htu⟩ (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (direct_radius j) (direct_numeric j)

/-- The 36 exact reflected quadratures lie in the disks at the independent reference centers. -/
theorem reflected_grid_disk (j : Fin 36) :
    ‖contourGrid (reflectedAnchor j) - reflectedGridCenter j‖ ≤ (2 / 10^14 : ℝ) := by
  obtain ⟨hl, hu, htl, htu⟩ := anchor_rectangle j
  have ht : HeightOK (reflectedAnchor j).im := by
    rw [reflected_im]
    exact ⟨htl, htu⟩
  have hs : -(1/4 : ℝ) ≤ (reflectedAnchor j).re := by rw [reflected_re]; linarith
  have ha : |(reflectedAnchor j).re| ≤ 2 := by rw [reflected_re, abs_le]; constructor <;> linarith
  exact grid_disk_of_model ht hs ha (reflected_radius j) (reflected_numeric j)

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

#print axioms direct_grid_disk
#print axioms reflected_grid_disk
#print axioms direct_contour_grid_error
#print axioms reflected_contour_grid_error

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
