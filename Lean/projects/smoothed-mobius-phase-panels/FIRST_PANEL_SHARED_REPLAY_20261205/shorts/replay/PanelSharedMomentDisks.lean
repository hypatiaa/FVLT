module

public import PanelMomentReferences
public import AuditPanelMoment000001To691009

set_option maxHeartbeats 0
set_option maxRecDepth 100000

@[expose] public section

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
open FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

private theorem checkedMomentCenters :
    ∀ r i (k : Fin 46),
      |panelMomentPayload.rationalMidpoint r i k.val - momentReferenceQ r i k| ≤ (1/10^18 : ℚ) := by
  intro r i k
  cases r <;> cases i <;> fin_cases k <;> decide +kernel

/-- The two true sets of 46 scaled Riemann–Siegel short-sum moments. -/
public theorem panelSharedMomentDisks :
    ∀ r (k : Fin 46), ‖scaledMoment r k.val - momentCenter r k‖ ≤ (1/10^17 : ℝ) :=
  moment_disks_of_rational_checks panelFullPackedCertificate checkedMomentCenters

#print axioms panelSharedMomentDisks
