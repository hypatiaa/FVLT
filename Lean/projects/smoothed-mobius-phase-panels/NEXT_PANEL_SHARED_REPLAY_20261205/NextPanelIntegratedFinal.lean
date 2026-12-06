module
public import NextPanelJoinedGate
import NextPanelShortFinal

/-! The next panel and its join with the first, with both short sums discharged. -/

@[expose] public section

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

private theorem checked_direct : DirectSumDisks := fun j => next_short_sum_disk false j
private theorem checked_reflected : ReflectedSumDisks := fun j => next_short_sum_disk true j

theorem everyNextSampleDisk_certified (j : Fin 36) :
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ) :=
  every_next_disk_of_sums checked_direct checked_reflected j

theorem nextPhasePanel_certified {s : ℂ} (hs : inWideNextPanel s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (100/9 : ℝ) :=
  next_panel_of_sums checked_direct checked_reflected hs

theorem firstTwoPhasePanels_certified {s : ℂ} (hs : inFirstTwoPanels s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (100/9 : ℝ) :=
  first_two_panels_of_sums checked_direct checked_reflected hs

#print axioms everyNextSampleDisk_certified
#print axioms nextPhasePanel_certified
#print axioms firstTwoPhasePanels_certified

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
