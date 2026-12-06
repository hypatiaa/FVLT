module

public import PanelMomentDisks
public import PanelMomentReferenceTable

/-! Compare packed dyadic moments with the independently chosen panel reference centres. -/

@[expose] public section

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

open PanelBatch

def momentReferenceQ (r i : Bool) (k : Fin 46) : ℚ :=
  ((if i then (momentNumerators r k).2 else (momentNumerators r k).1 : ℤ) : ℚ) / momentScale

private theorem momentReferenceQ_cast (r i : Bool) (k : Fin 46) :
    (momentReferenceQ r i k : ℝ) =
      if i then (momentCenter r k).im else (momentCenter r k).re := by
  cases i <;> simp [momentReferenceQ, momentCenter, rationalCenter]

private theorem real_check_of_rat {x y : ℚ} (h : |x-y| ≤ (1/10^18 : ℚ)) :
    |(x : ℝ) - (y : ℝ)| ≤ (1/10^18 : ℝ) := by
  have hc : ((|x-y| : ℚ) : ℝ) ≤ (((1/10^18 : ℚ)) : ℝ) := Rat.cast_le.2 h
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_pow, Rat.cast_one,
    Rat.cast_ofNat] using hc

theorem moment_disks_of_rational_checks {p : Packed} (h : p.Cert 1 691009)
    (checks : ∀ r i k, |p.rationalMidpoint r i k.val - momentReferenceQ r i k| ≤ (1/10^18 : ℚ)) :
    ∀ r k, ‖scaledMoment r k.val - momentCenter r k‖ ≤ (1/10^17 : ℝ) := by
  apply h.moment_disks momentCenter
  · intro r k
    simpa only [Packed.rationalMidpoint_cast, momentReferenceQ_cast, Bool.false_eq_true, ite_false]
      using real_check_of_rat (checks r false k)
  · intro r k
    simpa only [Packed.rationalMidpoint_cast, momentReferenceQ_cast, ite_true]
      using real_check_of_rat (checks r true k)

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

