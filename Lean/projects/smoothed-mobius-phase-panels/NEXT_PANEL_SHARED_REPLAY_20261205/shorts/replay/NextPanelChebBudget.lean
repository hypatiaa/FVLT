module

public import NextPanelChebBudgetChunk00
public import NextPanelChebBudgetChunk03
public import NextPanelChebBudgetChunk06
public import NextPanelChebBudgetChunk09
public import NextPanelChebBudgetChunk12
public import NextPanelChebBudgetChunk15
public import NextPanelChebBudgetChunk18
public import NextPanelChebBudgetChunk21
public import NextPanelChebBudgetChunk24
public import NextPanelChebBudgetChunk27
public import NextPanelChebBudgetChunk30
public import NextPanelChebBudgetChunk33

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

public theorem cheb_integer_budget (r : Bool) (j : Fin 36) :
    chebBudgetNum r j * 10^7 ≤ 9 * chebBudgetDen := by
  fin_cases j
  · exact cheb_integer_budget_from_00 r 0
  · exact cheb_integer_budget_from_00 r 1
  · exact cheb_integer_budget_from_00 r 2
  · exact cheb_integer_budget_from_03 r 0
  · exact cheb_integer_budget_from_03 r 1
  · exact cheb_integer_budget_from_03 r 2
  · exact cheb_integer_budget_from_06 r 0
  · exact cheb_integer_budget_from_06 r 1
  · exact cheb_integer_budget_from_06 r 2
  · exact cheb_integer_budget_from_09 r 0
  · exact cheb_integer_budget_from_09 r 1
  · exact cheb_integer_budget_from_09 r 2
  · exact cheb_integer_budget_from_12 r 0
  · exact cheb_integer_budget_from_12 r 1
  · exact cheb_integer_budget_from_12 r 2
  · exact cheb_integer_budget_from_15 r 0
  · exact cheb_integer_budget_from_15 r 1
  · exact cheb_integer_budget_from_15 r 2
  · exact cheb_integer_budget_from_18 r 0
  · exact cheb_integer_budget_from_18 r 1
  · exact cheb_integer_budget_from_18 r 2
  · exact cheb_integer_budget_from_21 r 0
  · exact cheb_integer_budget_from_21 r 1
  · exact cheb_integer_budget_from_21 r 2
  · exact cheb_integer_budget_from_24 r 0
  · exact cheb_integer_budget_from_24 r 1
  · exact cheb_integer_budget_from_24 r 2
  · exact cheb_integer_budget_from_27 r 0
  · exact cheb_integer_budget_from_27 r 1
  · exact cheb_integer_budget_from_27 r 2
  · exact cheb_integer_budget_from_30 r 0
  · exact cheb_integer_budget_from_30 r 1
  · exact cheb_integer_budget_from_30 r 2
  · exact cheb_integer_budget_from_33 r 0
  · exact cheb_integer_budget_from_33 r 1
  · exact cheb_integer_budget_from_33 r 2

#print axioms cheb_integer_budget

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
