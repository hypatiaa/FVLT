module

public import Sample8ShortSum
import Sample8ShortSumFinalize
meta import Sample8ShortSumFinalize
meta import Sample8ShortSum
import ShortSum000001To691009

open FVLT.PhaseAwarePanels.FirstPanel.Sample8ShortSum
set_option maxHeartbeats 0
set_option maxRecDepth 8192

public theorem sample8PairedShortSumDisks : directDisk ∧ reflectedDisk :=
  certifiedPairedShortSumDisks% paired1To691009
#print axioms sample8PairedShortSumDisks
