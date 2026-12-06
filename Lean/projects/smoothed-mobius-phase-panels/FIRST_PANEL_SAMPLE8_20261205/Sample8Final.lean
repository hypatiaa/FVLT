module

public import Sample8ShortSumBridge
public import AuditShortSum000001To691009

/-- The original recorded rectangle at j = 8, the first panel sample with real part below one. -/
public theorem sample8Box_certified :
    FVLT.PhaseAwarePanels.FirstPanel.Sample8.actualBox :=
  FVLT.PhaseAwarePanels.FirstPanel.Sample8.actualBox_of_short_sum_disks sample8PairedShortSumDisks

#print axioms sample8Box_certified
