import Rough47
open Real MeasureTheory
namespace Constant47
theorem gap : (0.025:ℝ) < 1 - log 3 + (∫ u in (1:ℝ)..2, log (3-u)/u)/2 := by
  have h3 : log 3 < 1.105 := by
    apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ)<3)).mpr
    rw [show (1.105:ℝ) = 1 + 0.105 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9, add_one_le_exp 0.105]
  have dom : Set.uIcc (1:ℝ) 2 = Set.Icc 1 2 := Set.uIcc_of_le (by norm_num)
  have h1 : IntervalIntegrable (fun u : ℝ => 1 / u) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [dom]
    exact continuousOn_const.div continuousOn_id (by intro x hx; exact ne_of_gt (by linarith [hx.1] : 0 < x))
  have h2 : IntervalIntegrable (fun u : ℝ => log (3-u)/u) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [dom]
    refine ((continuousOn_const.sub continuousOn_id).log ?_).div continuousOn_id ?_
    · intro x hx
      change (3:ℝ)-x ≠ 0
      linarith [hx.2]
    · intro x hx
      change x ≠ 0
      linarith [hx.1]
  have hf : IntervalIntegrable (fun u : ℝ => log 2 * (2*(1/u)-1)) volume 1 2 :=
    ((h1.const_mul 2).sub intervalIntegrable_const).const_mul _
  have low := intervalIntegral.integral_mono_on (by norm_num : (1:ℝ) ≤ 2) hf h2 (by
    intro x hx
    have e := strictConcaveOn_log_Ioi.concaveOn.2 (show (2:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (1:ℝ) ∈ Set.Ioi 0 by norm_num) (sub_nonneg.mpr hx.2)
      (sub_nonneg.mpr hx.1) (by ring)
    simp only [smul_eq_mul,log_one,mul_zero,add_zero] at e
    rw [show (2-x)*2+(x-1)*1=3-x by ring] at e
    have hx0 : 0 < x := by linarith [hx.1]
    rw [le_div_iff₀ hx0]
    convert e using 1
    field_simp
    )
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (h1.const_mul 2)
    intervalIntegrable_const,intervalIntegral.integral_const_mul,integral_one_div (by rw [dom]; norm_num),
    intervalIntegral.integral_const,smul_eq_mul,div_one] at low
  nlinarith [log_two_gt_d9]
#print axioms gap
end Constant47
