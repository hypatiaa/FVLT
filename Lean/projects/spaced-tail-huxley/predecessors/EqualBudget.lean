import Trilinear12

namespace AtlasLog.EqualBudget
open MeasureTheory Finset LowerEdgeTrilinear
noncomputable section

def tail (N T u : ℝ) := N/u^2 + T * min (1/u^2) (N/u^6)

/-- The transition between the ordinary and large-value bounds is u = N^(1/4). -/
theorem level_cost (u z S T : ℝ) (hu : 0<u) (hz : 0≤z) (ht : 0≤T) :
    min ((2*u)^3) ((2*u)^2*S) * tail (z^4) T u ≤ 4*z^4*S + 8*T*z := by
  let m := min ((2*u)^3) ((2*u)^2*S)
  have first : m * (z^4/u^2) ≤ 4*z^4*S := by
    calc _ ≤ ((2*u)^2*S) * (z^4/u^2) := by gcongr; exact min_le_right .. 
         _ = _ := by field_simp; ring
  have second : m * min (1/u^2) (z^4/u^6) ≤ 8*z := by
    by_cases h : u ≤ z
    · calc _ ≤ ((2*u)^3) * (1/u^2) := mul_le_mul (min_le_left ..) (min_le_left ..)
               (le_min (by positivity) (by positivity)) (by positivity)
           _ = 8*u := by field_simp; ring
           _ ≤ _ := by linarith
    · have zu := (lt_of_not_ge h).le
      have c : z^3 ≤ u^3 := by gcongr
      calc _ ≤ ((2*u)^3)*(z^4/u^6) := mul_le_mul (min_le_left ..) (min_le_right ..)
               (le_min (by positivity) (by positivity)) (by positivity)
           _ = 8*z^4/u^3 := by field_simp; ring
           _ ≤ _ := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left c hz]
  change m * (z^4/u^2 + T*min (1/u^2) (z^4/u^6)) ≤ _
  linarith only [first, mul_le_mul_of_nonneg_left second ht,
    show m*(z^4/u^2+T*min (1/u^2) (z^4/u^6)) =
      m*(z^4/u^2)+T*(m*min (1/u^2) (z^4/u^6)) by ring]

theorem fourth_length {X : ℝ} (hx : 0<X) :
    (X^(1/12:ℝ))^4 = X^(1/3:ℝ) := by
  calc _ = (X^(1/12:ℝ))^(4:ℝ) := by norm_num
       _ = _ := by rw [←Real.rpow_mul hx.le]; norm_num

theorem main_scale {X : ℝ} (hx : 0<X) :
    X^(1/3:ℝ)*Real.sqrt (X^(1/3:ℝ)) = Real.sqrt X := by
  rw [Real.sqrt_eq_rpow, ←Real.rpow_mul hx.le, ← Real.rpow_add hx, Real.sqrt_eq_rpow]
  norm_num

/-- Uniform comparison of the T N^(1/4) term to the desired scale, retaining W. -/
theorem time_scale {X W Q : ℝ} (hx : 1 ≤ X) (hw : 0 ≤ W)
    (wmax : W ≤ X^(1/40000:ℝ)) (qmax : Q ≤ X^(247/600:ℝ)) :
    Q * X^(1/12:ℝ) * W^(1/3:ℝ) ≤ Real.sqrt X := by
  have xp := zero_lt_one.trans_le hx
  calc _ ≤ (X^(247/600:ℝ)*X^(1/12:ℝ)) * (X^(1/40000:ℝ))^(1/3:ℝ) := by gcongr
       _ = X^((247/600+1/12)+(1/40000)*(1/3):ℝ) := by
         rw [←Real.rpow_mul xp.le, ←Real.rpow_add xp, ←Real.rpow_add xp]
       _ ≤ Real.sqrt X := by rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le hx; norm_num

end
end AtlasLog.EqualBudget
