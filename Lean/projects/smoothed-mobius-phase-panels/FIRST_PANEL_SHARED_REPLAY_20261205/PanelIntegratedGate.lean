module

public import PanelBatchAssembly
public import PanelMomentToSums
import PanelGridFinal

/-! Attach the complete shared contour certificate to the panel assembly. -/

@[expose] public section

namespace FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

open Complex Zeta.RiemannSiegel SharedShorts

def MomentDisks : Prop :=
  ∀ (r : Bool) (k : Fin 46), ‖scaledMoment r k.val - momentCenter r k‖ ≤ (1/10^17 : ℝ)

private theorem direct_contour_disks : DirectContourDisks := by
  intro j
  have hgrid := SharedGrid.direct_grid_disk j
  have herror := SharedGrid.direct_contour_grid_error j
  rw [show PanelContour.crossing = crossing by norm_num [PanelContour.crossing, crossing]] at herror
  have h := norm_add_le (contourIntegral (anchor j) crossing - PanelEndpoint.contourGrid (anchor j))
    (PanelEndpoint.contourGrid (anchor j) - directGridCenter j)
  rw [sub_add_sub_cancel] at h
  linarith

private theorem reflected_contour_disks : ReflectedContourDisks := by
  intro j
  have hgrid := SharedGrid.reflected_grid_disk j
  have herror := SharedGrid.reflected_contour_grid_error j
  rw [show PanelContour.crossing = crossing by norm_num [PanelContour.crossing, crossing]] at herror
  have h := norm_add_le (contourIntegral (reflectedAnchor j) crossing - PanelEndpoint.contourGrid (reflectedAnchor j))
    (PanelEndpoint.contourGrid (reflectedAnchor j) - reflectedGridCenter j)
  rw [sub_add_sub_cancel] at h
  linarith

theorem every_sample_disk_of_moments (hm : MomentDisks) (j : Fin 36) :
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (1/10^10 : ℝ) :=
  all_sample_disks (fun k => complete_sum_disk hm false k)
    (fun k => complete_sum_disk hm true k)
    direct_contour_disks reflected_contour_disks j

#print axioms every_sample_disk_of_moments

end FVLT.PhaseAwarePanels.FirstPanel.PanelBatch
