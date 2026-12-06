module

public import PanelMomentBuilder
meta import PanelMomentBuilder
public import PanelMoment000001To691009

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
set_option maxHeartbeats 0
set_option maxRecDepth 8192

@[expose] public def panelMomentPayload : Packed := panelMomentPayload% panelMoment1To691009
public theorem panelFullPackedCertificate : panelMomentPayload.Cert 1 691009 :=
  panelMoment1To691009
#print axioms panelFullPackedCertificate
