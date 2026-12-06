import SmoothedMobiusPhasePanels

/-! Geometry of the next half-unit phase panel. -/

noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel

def height : ℝ := 3000175332800
def center : ℂ := ⟨19 / 20, height - 5 / 4⟩
def scaled (s : ℂ) : ℂ := ((100 / 27 : ℝ) : ℂ) * (s - center)
def q : ℝ := 3 / 8
def folded (a : ℕ → ℂ) (k : ℕ) : ℂ := a k + aliasTail a 36 k
def samplePoint (j : Fin 36) : ℂ :=
  center + (27 / 100 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * j.val / 36)

end FVLT.PhaseAwarePanels.NextPanel
