import GammaTwo
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HookRH.Archimedean

private theorem gammaPDF_two_one {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 2 1 x = ENNReal.ofReal (x * Real.exp (-x)) := by
  rw [gammaPDF_of_nonneg hx, show Real.Gamma 2 = 1 by simp]
  norm_num

private theorem gammaPDF_three_one {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 3 1 x = ENNReal.ofReal ((x ^ 2 / 2) * Real.exp (-x)) := by
  have hg : Real.Gamma 3 = 2 := by simp
  rw [gammaPDF_of_nonneg hx, hg]
  norm_num
  congr 1
  ring

private theorem gamma_convolution_integrand (t x : ℝ) :
    gammaPDF 2 1 x * gammaPDF 1 1 (-x + t) =
      (Icc 0 t).indicator (fun y ↦ ENNReal.ofReal (y * Real.exp (-t))) x := by
  by_cases hx : x ∈ Icc 0 t
  · have ht : 0 ≤ -x + t := by linarith [hx.2]
    have hpdf : gammaPDF 1 1 (-x + t) = ENNReal.ofReal (Real.exp (-(-x + t))) := by
      simp [gammaPDF_of_nonneg ht]
    rw [indicator_of_mem hx, gammaPDF_two_one hx.1, hpdf,
      ← ENNReal.ofReal_mul (mul_nonneg hx.1 (Real.exp_pos _).le), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  · rw [indicator_of_notMem hx]
    by_cases hx0 : 0 ≤ x
    · have hxt : t < x := lt_of_not_ge (fun h ↦ hx ⟨hx0, h⟩)
      rw [gammaPDF_of_neg (by linarith : -x + t < 0), mul_zero]
    · rw [gammaPDF_of_neg (lt_of_not_ge hx0), zero_mul]

/-- The sum of independent shape-two and shape-one, rate-one Gamma variables. -/
theorem map_add_gamma_two_prod_gamma_one :
    Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((gammaMeasure 2 1).prod (gammaMeasure 1 1)) = gammaMeasure 3 1 := by
  change (gammaMeasure 2 1).conv (gammaMeasure 1 1) = gammaMeasure 3 1
  have hpdf (a : ℝ) : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal a 1).ennreal_ofReal
  unfold gammaMeasure
  rw [conv_withDensity_eq_lconvolution (hpdf 2) (hpdf 1)]
  congr 1
  funext t
  change (∫⁻ x : ℝ, gammaPDF 2 1 x * gammaPDF 1 1 (-x + t)) = gammaPDF 3 1 t
  simp_rw [gamma_convolution_integrand]
  rw [lintegral_indicator measurableSet_Icc]
  by_cases ht : 0 ≤ t
  · have hcont : Continuous (fun x : ℝ ↦ x * Real.exp (-t)) :=
      continuous_id.mul continuous_const
    have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-t)) (Icc 0 t) :=
      hcont.continuousOn.integrableOn_Icc
    have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Icc 0 t)]
        fun x ↦ x * Real.exp (-t) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      exact mul_nonneg hx.1 (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, gammaPDF_three_one ht]
    congr 1
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht, integral_id]
    ring
  · rw [Icc_eq_empty ht, gammaPDF_of_neg (lt_of_not_ge ht)]
    simp

end HookRH.Archimedean

#print axioms HookRH.Archimedean.map_add_gamma_two_prod_gamma_one
