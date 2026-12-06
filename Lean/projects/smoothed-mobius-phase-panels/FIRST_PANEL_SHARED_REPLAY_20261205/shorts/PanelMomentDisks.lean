module

public import PanelMomentBlocks

/-! Convert certified packed components into complex disks for the 92 moment coefficients. -/

@[expose] public section

open scoped BigOperators Nat

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

private theorem scaledMoment_re (r : Bool) (k : ℕ) :
    (scaledMoment r k).re = realMoment 1 691009 r false k := by
  have hi : Finset.Ico (1 : ℕ) 691009 = Finset.Icc 1 691008 :=
    Finset.Ico_add_one_right_eq_Icc 1 691008
  unfold scaledMoment realMoment
  rw [hi, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [realMomentTerm, component_eq_power n (Finset.mem_Icc.mp hn).1 r false,
    Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rfl

private theorem scaledMoment_im (r : Bool) (k : ℕ) :
    (scaledMoment r k).im = realMoment 1 691009 r true k := by
  have hi : Finset.Ico (1 : ℕ) 691009 = Finset.Icc 1 691008 :=
    Finset.Ico_add_one_right_eq_Icc 1 691008
  unfold scaledMoment realMoment
  rw [hi, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [realMomentTerm, component_eq_power n (Finset.mem_Icc.mp hn).1 r true,
    Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rfl

/-- Rational version of one packed midpoint, suitable for an exact finite check. -/
def Packed.rationalMidpoint (p : Packed) (r i : Bool) (k : ℕ) : ℚ :=
  ((digit radix (p.encoded (phaseLane r i)) k : ℚ) -
    2 * (dyadic : ℚ) * (digit radix (p.encoded 0) k : ℚ)) /
    ((dyadic : ℚ)^(k+1) * (k ! : ℚ))

theorem Packed.rationalMidpoint_cast (p : Packed) (r i : Bool) (k : ℕ) :
    (p.rationalMidpoint r i k : ℝ) = p.midpoint r i k := by
  simp only [Packed.rationalMidpoint, Packed.midpoint, fromLanes, Rat.cast_div, Rat.cast_sub,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_pow]

/-- All 92 true moment disks follow from the packed certificate and rational centre comparisons. -/
theorem Packed.Cert.moment_disks {p : Packed} (h : p.Cert 1 691009)
    (c : Bool → Fin 46 → ℂ)
    (hR : ∀ r k, |p.midpoint r false k.val - (c r k).re| ≤ (1/10^18 : ℝ))
    (hI : ∀ r k, |p.midpoint r true k.val - (c r k).im| ≤ (1/10^18 : ℝ)) :
    ∀ r k, ‖scaledMoment r k.val - c r k‖ ≤ (1/10^17 : ℝ) := by
  intro r k
  have hL : (691009 : ℕ) - 1 ≤ 691008 := by decide
  have hRe := h.bound hL r false k.val k.isLt
  have hIm := h.bound hL r true k.val k.isLt
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, scaledMoment_re, scaledMoment_im]
  have hr := (abs_sub_le _ (p.midpoint r false k.val) _).trans (add_le_add hRe (hR r k))
  have hi := (abs_sub_le _ (p.midpoint r true k.val) _).trans (add_le_add hIm (hI r k))
  exact (add_le_add hr hi).trans (by norm_num [componentErr, dyadic])

end FVLT.PhaseAwarePanels.FirstPanel.SharedShorts
