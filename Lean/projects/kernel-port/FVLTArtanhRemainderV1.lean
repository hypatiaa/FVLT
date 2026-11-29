import FVLTVernierZetaV1
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Exact artanh remainder bound by derivative comparison, without numerical approximation. -/
namespace FVLT.ArtanhRemainderV1
noncomputable section
open Set

def logForm (x : ℝ) : ℝ := (1/2:ℝ)*(Real.log (1+x)-Real.log (1-x))
def lowerGap (x : ℝ) : ℝ := logForm x-x
def upperGap (x : ℝ) : ℝ := x+x^3/(3*(1-x^2))-logForm x

theorem logForm_eq_artanh (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) : logForm x=Real.artanh x := by
  rw [Real.artanh_eq_half_log ⟨le_of_lt hx.1,le_of_lt hx.2⟩,
    Real.log_div (by linarith [hx.1] : 1+x ≠ 0) (by linarith [hx.2] : 1-x ≠ 0)]
  rfl

theorem hasDerivAt_logForm (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt logForm (1/(1-x^2)) x := by
  have hp : HasDerivAt (fun y : ℝ => Real.log (1+y)) (1/(1+x)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).log (by linarith [hx.1] : 1+x ≠ 0) using 1 <;> norm_num
  have hm : HasDerivAt (fun y : ℝ => Real.log (1-y)) (-1/(1-x)) x := by
    convert ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log (by linarith [hx.2] : 1-x ≠ 0) using 1 <;> norm_num
  have hD : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  convert (hp.sub hm).const_mul (1/2:ℝ) using 1
  · funext y
    dsimp [logForm]
  · field_simp [show 1+x≠0 by linarith [hx.1],show 1-x≠0 by linarith [hx.2]]
    ring

theorem hasDerivAt_lowerGap (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt lowerGap (x^2/(1-x^2)) x := by
  have hD : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  convert (hasDerivAt_logForm x hx).sub (hasDerivAt_id x) using 1
  · rfl
  · field_simp
    ring

theorem hasDerivAt_upperGap (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt upperGap (2*x^4/(3*(1-x^2)^2)) x := by
  have hD : 1-x^2 ≠ 0 := by nlinarith [hx.1,hx.2]
  have hd : 3*(1-x^2) ≠ 0 := mul_ne_zero (by norm_num) hD
  have hr := ((hasDerivAt_id x).pow 3).div
    (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).const_mul 3) hd
  convert ((hasDerivAt_id x).add hr).sub (hasDerivAt_logForm x hx) using 1
  · rfl
  · dsimp
    field_simp
    ring

theorem nonneg_from_derivative {f d : ℝ → ℝ} {x : ℝ} (hx : 0≤x)
    (h0 : f 0=0) (hd : ∀ y ∈ Icc 0 x, HasDerivAt f (d y) y)
    (hpos : ∀ y ∈ Icc 0 x, 0≤d y) : 0≤f x := by
  have hm : MonotoneOn f (Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [(hd y (interior_subset hy)).deriv]; exact hpos y (interior_subset hy))
  have h := hm ⟨le_refl 0,hx⟩ ⟨hx,le_refl x⟩ hx
  rwa [h0] at h

theorem absolute_remainder (x : ℝ) (hx0 : 0≤x) (hx1 : x<1) :
    0≤Real.artanh x-x ∧ Real.artanh x-x≤x^3/(3*(1-x^2)) := by
  have hdomain : ∀ y ∈ Icc 0 x, y ∈ Ioo (-1:ℝ) 1 := by intro y hy; constructor <;> linarith [hy.1,hy.2]
  have hden : ∀ y ∈ Icc 0 x, 0<1-y^2 := by
    intro y hy
    nlinarith [hy.1,hy.2]
  have hl : 0≤lowerGap x := nonneg_from_derivative hx0 (by simp [lowerGap,logForm])
    (fun y hy => hasDerivAt_lowerGap y (hdomain y hy))
    (fun y hy => div_nonneg (sq_nonneg y) (le_of_lt (hden y hy)))
  have hu : 0≤upperGap x := nonneg_from_derivative hx0 (by simp [upperGap,logForm])
    (fun y hy => hasDerivAt_upperGap y (hdomain y hy))
    (fun y hy => div_nonneg (by positivity) (by positivity))
  rw [lowerGap,logForm_eq_artanh x (hdomain x ⟨hx0,le_refl x⟩)] at hl
  rw [upperGap,logForm_eq_artanh x (hdomain x ⟨hx0,le_refl x⟩)] at hu
  exact ⟨hl,by linarith⟩

theorem relative_remainder (x : ℝ) (hx0 : 0<x) (hx1 : x<1) :
    0≤(Real.artanh x-x)/x ∧ (Real.artanh x-x)/x≤x^2/(3*(1-x^2)) := by
  have h := absolute_remainder x (le_of_lt hx0) hx1
  constructor
  · exact div_nonneg h.1 (le_of_lt hx0)
  · apply (div_le_iff₀ hx0).mpr
    have he : x^3/(3*(1-x^2)) = x^2/(3*(1-x^2))*x := by ring
    linarith [h.2]

end
end FVLT.ArtanhRemainderV1
