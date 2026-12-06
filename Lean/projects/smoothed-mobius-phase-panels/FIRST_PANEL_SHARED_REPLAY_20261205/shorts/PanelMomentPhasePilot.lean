module

public import PanelMomentPhase
public meta import PanelMomentPhase

@[expose] public section

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

def phasePilotFirst := panelPhaseRow% 1
def phasePilotEarly := panelPhaseRow% 17
def phasePilotLate := panelPhaseRow% 690497
def phasePilotLast := panelPhaseRow% 691008

#print axioms phasePilotFirst
#print axioms phasePilotLast
