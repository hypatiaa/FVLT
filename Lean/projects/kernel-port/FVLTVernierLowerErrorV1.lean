import FVLTVernierErrorV1

/-! Cubic lower remainder and exact fourth-factorial relative-error obstruction. -/
namespace FVLT.VernierLowerErrorV1
open VernierZetaV1 VernierErrorV1 ArtanhRemainderV1 Set
noncomputable section

def cubicGap (x : ℝ) : ℝ := lowerGap x-x^3/3

theorem hasDerivAt_cubicGap (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt cubicGap (x^4/(1-x^2)) x := by
  have hD : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  have hc := ((hasDerivAt_id x).pow 3).div_const 3
  convert (hasDerivAt_lowerGap x hx).sub hc using 1
  · rfl
  · dsimp
    field_simp
    ring

theorem cubic_lower_remainder (x : ℝ) (hx0 : 0≤x) (hx1 : x<1) :
    x^3/3 ≤ Real.artanh x-x := by
  have hd : ∀ y ∈ Icc 0 x, y ∈ Ioo (-1:ℝ) 1 := by
    intro y hy
    constructor <;> linarith [hy.1,hy.2]
  have h : 0≤cubicGap x := nonneg_from_derivative hx0 (by simp [cubicGap,lowerGap,logForm])
    (fun y hy => hasDerivAt_cubicGap y (hd y hy))
    (fun y hy => div_nonneg (by positivity) (by nlinarith [hy.1,hy.2]))
  rw [cubicGap,lowerGap,logForm_eq_artanh x (hd x ⟨hx0,le_refl x⟩)] at h
  linarith

theorem cubic_relative_lower (x : ℝ) (hx0 : 0<x) (hx1 : x<1) :
    x^2/3 ≤ (Real.artanh x-x)/x := by
  apply (le_div_iff₀ hx0).mpr
  have he : x^2/3*x=x^3/3 := by ring
  rw [he]
  exact cubic_lower_remainder x (le_of_lt hx0) hx1

theorem shell_relative_lower (N : ℕ) (hN : 2≤N) :
    ((N:ℝ)⁻¹)^2/3 ≤ relativeError N := by
  have hx := reciprocal_domain N hN
  exact cubic_relative_lower ((N:ℝ)⁻¹) hx.1 hx.2

theorem fourth_factorial_error : (1:ℝ)/2000 < relativeError (Nat.factorial 4) := by
  have hl : (1:ℝ)/1728 ≤ relativeError 24 := by
    have h := shell_relative_lower 24 (by norm_num)
    norm_num at h
    exact h
  change (1:ℝ)/2000 < relativeError 24
  linarith

end
end FVLT.VernierLowerErrorV1
