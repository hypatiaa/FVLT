module
public import NextPanelBatchAssembly
public import NextPanelWide
public import FirstPanelWider
import NextPanelGridFinal

/-! Join the two panels using the actual next contour certificates. -/

@[expose] public section

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open Zeta.RiemannSiegel

private theorem direct_contour_disks : DirectContourDisks := by
  intro j
  have hgrid := Grid.direct_grid_disk j
  have herror := Grid.direct_contour_grid_error j
  rw [show PanelContour.crossing = crossing by norm_num [PanelContour.crossing, crossing]] at herror
  have h := norm_add_le (contourIntegral (anchor j) crossing - PanelEndpoint.contourGrid (anchor j))
    (PanelEndpoint.contourGrid (anchor j) - directGridCenter j)
  rw [sub_add_sub_cancel] at h
  linarith

private theorem reflected_contour_disks : ReflectedContourDisks := by
  intro j
  have hgrid := Grid.reflected_grid_disk j
  have herror := Grid.reflected_contour_grid_error j
  rw [show PanelContour.crossing = crossing by norm_num [PanelContour.crossing, crossing]] at herror
  have h := norm_add_le (contourIntegral (reflectedAnchor j) crossing - PanelEndpoint.contourGrid (reflectedAnchor j))
    (PanelEndpoint.contourGrid (reflectedAnchor j) - reflectedGridCenter j)
  rw [sub_add_sub_cancel] at h
  linarith

theorem every_next_disk_of_sums (hd : DirectSumDisks) (hr : ReflectedSumDisks) (j : Fin 36) :
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ) :=
  all_sample_disks hd hr direct_contour_disks reflected_contour_disks j

theorem next_panel_of_sums (hd : DirectSumDisks) (hr : ReflectedSumDisks)
    {s : ℂ} (hs : inWideNextPanel s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (100/9 : ℝ) :=
  wide_next_of_sample_disks hs (every_next_disk_of_sums hd hr)

def inFirstTwoPanels (s : ℂ) : Prop :=
  18/25 ≤ s.re ∧ s.re ≤ 1 ∧ height - 2 ≤ s.im ∧ s.im ≤ height - 1

theorem first_two_panels_of_sums (hd : DirectSumDisks) (hr : ReflectedSumDisks)
    {s : ℂ} (hs : inFirstTwoPanels s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (100/9 : ℝ) := by
  rcases hs with ⟨hrlo, hrhi, hilo, hihi⟩
  by_cases hj : s.im ≤ height - 3/2
  · have hfirst : FirstPanel.inWiderFirstPanel s := by
      exact ⟨hrlo, hrhi, hilo, hj⟩
    obtain ⟨hne, hbound⟩ := FirstPanel.firstPhasePanel_wider hfirst
    exact ⟨hne, hbound.trans (by norm_num)⟩
  · exact next_panel_of_sums hd hr ⟨hrlo, hrhi, (lt_of_not_ge hj).le, hihi⟩

#print axioms first_two_panels_of_sums

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
