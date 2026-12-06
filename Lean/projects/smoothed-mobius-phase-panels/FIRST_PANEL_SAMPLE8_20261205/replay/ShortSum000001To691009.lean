module

public import Sample8ShortSum
meta import Sample8ShortSum
import ShortSum000001To524289
import ShortSum524289To691009

open FVLT.PhaseAwarePanels.FirstPanel.Sample8ShortSum
set_option maxHeartbeats 0
set_option maxRecDepth 8192

sample8_short_sum_theorem paired1To691009 := joinSample8ShortSumNear% 1 524289 691009 paired1To524289 paired524289To691009
