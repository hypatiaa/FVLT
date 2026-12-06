module
public import PanelMomentBuilder
meta import PanelMomentBuilder
public import PanelMoment000001To001025
open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
@[expose] public def exportPilotPayload : Packed := panelMomentPayload% panelMoment1To1025
public theorem exportPilotCert : exportPilotPayload.Cert 1 1025 := panelMoment1To1025
#print axioms exportPilotCert
