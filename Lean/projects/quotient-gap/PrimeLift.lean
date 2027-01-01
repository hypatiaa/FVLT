import Mathlib
namespace PrimeLift

theorem boundary (X H d : ℝ) (hd : 0 < d) :
    (H/d)^5 ≤ (X/d)^3 ↔ H^5 ≤ X^3*d^2 := by
  rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  conv_lhs => rhs; rw [show X^3*d^5 = X^3*d^2*d^3 by ring]
  exact mul_le_mul_iff_left₀ (by positivity : 0 < d^3)

theorem cutoff (X H d : ℝ) (hx : 0 < X) (hh : 0 ≤ H) (hd : 0 < d)
    (w : H^3 ≤ X^2) (k : X ≤ d^6) : (H/d)^5 ≤ (X/d)^3 := by
  apply (boundary X H d hd).2
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    (H^5)^3 = (H^3)^5 := by ring
    _ ≤ (X^2)^5 := by gcongr
    _ = X^9 * X := by ring
    _ ≤ X^9 * d^6 := by gcongr
    _ = (X^3*d^2)^3 := by ring

theorem low (X H d : ℝ) (hd : 0 < d) (w : H^2 ≤ X) (k : 1 ≤ d) :
    (H/d)^2 ≤ X/d := by
  rw [div_pow, div_le_div_iff₀ (by positivity) hd]
  nlinarith [mul_le_mul_of_nonneg_right w hd.le,
    mul_le_mul_of_nonneg_left k (show 0 ≤ X*d by exact mul_nonneg (by nlinarith) hd.le)]

theorem high (X H d : ℝ) (hh : 0 ≤ H) (hx : 0 < X) (hd : 0 < d)
    (w : H^3 ≤ X^2) (k : X ≤ d^3) : (H/d)^2 ≤ X/d := by
  rw [div_pow, div_le_div_iff₀ (by positivity) hd]
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    (H^2*d)^3 = (H^3)^2*d^3 := by ring
    _ ≤ (X^2)^2*d^3 := by gcongr
    _ = X^3*d^3*X := by ring
    _ ≤ X^3*d^3*d^3 := by gcongr
    _ = (X*d^2)^3 := by ring

theorem margins : 6*(1/8:ℝ)+3*(1/8)^2=51/64 ∧
    6*(1/18:ℝ)+3*(1/18)^2=37/108 ∧
    6*(1/72:ℝ)-3*(1/72)^2=143/1728 := by norm_num

theorem gap (r z : ℝ) (hr : 0 ≤ r) (hu : r ≤ 1/8) (hz : |z| ≤ r) :
    |6*z-3*r^2| ≤ 51/64 := by
  rw [abs_le] at hz ⊢
  constructor <;> nlinarith [mul_nonneg hr (sub_nonneg.mpr hu)]

open Filter Topology
theorem contradiction (r z e : ℕ → ℝ) (R Z : ℝ) (hr : Tendsto r atTop (𝓝 R))
    (hz : Tendsto z atTop (𝓝 Z)) (he : Tendsto e atTop (𝓝 0))
    (lo : 0 ≤ R) (hi : R ≤ 1/8) (bound : |Z| ≤ R) :
    ¬ (∀ᶠ i in atTop, 1 ≤ |6*z i-3*(r i)^2|+e i) := by
  intro h
  have h1 := ge_of_tendsto (((hz.const_mul 6).sub ((hr.pow 2).const_mul 3)).abs.add he) h
  linarith [gap R Z lo hi bound]

theorem combine (A B C E : ℝ) (hc : 0 ≤ C) (h : A ≤ C*E) (k : B ≤ C*(E+A)) :
    B ≤ C*(1+C)*E := by
  nlinarith [mul_le_mul_of_nonneg_left h hc]

end PrimeLift

#print axioms PrimeLift.boundary
#print axioms PrimeLift.cutoff
#print axioms PrimeLift.low
#print axioms PrimeLift.high
#print axioms PrimeLift.margins
#print axioms PrimeLift.gap
#print axioms PrimeLift.contradiction
#print axioms PrimeLift.combine
