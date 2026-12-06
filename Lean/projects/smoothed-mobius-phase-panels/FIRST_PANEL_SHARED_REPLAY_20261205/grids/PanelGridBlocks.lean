import PanelGridFormula

/-! Paired real and imaginary enclosure builder for signed quadrature nodes. -/

open Lean Elab Term Meta BSN Enclosure

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open Complex PanelContour FirstSample

theorem cosh_at_half (x : ℝ) :
    Real.cosh x = (Real.exp x + Real.exp (-x)) * sfrac false 1 2 := by
  rw [Real.cosh_eq, sfrac_false_div]
  ring

theorem sinh_at_half (x : ℝ) :
    Real.sinh x = (Real.exp x - Real.exp (-x)) * sfrac false 1 2 := by
  rw [Real.sinh_eq, sfrac_false_div]
  ring

def gridRange (t σ : ℝ) (a b : ℕ) : ℂ := ∑ i ∈ Finset.Ico a b, gridRow t σ i

theorem gridRange_re (t σ : ℝ) (a b : ℕ) :
    (gridRange t σ a b).re = ∑ i ∈ Finset.Ico a b, (gridRow t σ i).re :=
  map_sum Complex.reCLM (gridRow t σ) (Finset.Ico a b)

theorem gridRange_im (t σ : ℝ) (a b : ℕ) :
    (gridRange t σ a b).im = ∑ i ∈ Finset.Ico a b, (gridRow t σ i).im :=
  map_sum Complex.imCLM (gridRow t σ) (Finset.Ico a b)

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
