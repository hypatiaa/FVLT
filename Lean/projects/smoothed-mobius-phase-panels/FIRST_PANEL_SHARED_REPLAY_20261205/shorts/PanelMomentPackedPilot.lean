module

public import PanelMomentBuilder
meta import PanelMomentBuilder

set_option maxHeartbeats 0
set_option maxRecDepth 8192

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

panel_moment_theorem panelMomentEarlyPilot := panelMomentBlock% 1 65
panel_moment_theorem panelMomentLatePilot := panelMomentBlock% 690945 691009

#print axioms panelMomentEarlyPilot
#print axioms panelMomentLatePilot
