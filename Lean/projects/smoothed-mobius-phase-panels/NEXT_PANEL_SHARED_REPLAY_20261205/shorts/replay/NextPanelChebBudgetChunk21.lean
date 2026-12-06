module

public import NextPanelChebData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

public theorem cheb_integer_budget_from_21 (r : Bool) (j : Fin 3) :
    chebBudgetNum r ⟨21+j.val, by omega⟩ * 10^7 ≤ 9 * chebBudgetDen := by
  cases r <;> fin_cases j <;> decide +kernel

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
