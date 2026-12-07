import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gamma

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace HookRH.Archimedean

private theorem gammaPDF_one_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 1 1 x = ENNReal.ofReal (Real.exp (-x)) := by
  simp [gammaPDF_of_nonneg hx]

private theorem gammaPDF_two_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    gammaPDF 2 1 x = ENNReal.ofReal (x * Real.exp (-x)) := by
  have hgamma : Real.Gamma 2 = 1 := by simp
  rw [gammaPDF_of_nonneg hx, hgamma]
  norm_num

private theorem gammaPDF_one_one_mul_sub (t x : ℝ) :
    gammaPDF 1 1 x * gammaPDF 1 1 (t - x) =
      (Icc 0 t).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) x := by
  by_cases hx : x ∈ Icc 0 t
  · rw [indicator_of_mem hx, gammaPDF_one_one_of_nonneg hx.1,
      gammaPDF_one_one_of_nonneg (sub_nonneg.mpr hx.2),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  · rw [indicator_of_notMem hx]
    by_cases hx0 : 0 ≤ x
    · have hxt : t < x := lt_of_not_ge (fun h => hx ⟨hx0, h⟩)
      rw [gammaPDF_of_neg (sub_neg.mpr hxt), mul_zero]
    · rw [gammaPDF_of_neg (lt_of_not_ge hx0), zero_mul]

/-- The sum of two independent unit-rate Gamma variables of shape one has shape two. -/
theorem map_add_gamma_one_prod_gamma_one :
    Measure.map (fun p : ℝ × ℝ ↦ p.1 + p.2)
      ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) = gammaMeasure 2 1 := by
  change (gammaMeasure 1 1).conv (gammaMeasure 1 1) = gammaMeasure 2 1
  have hpdf : Measurable (gammaPDF 1 1) :=
    (measurable_gammaPDFReal 1 1).ennreal_ofReal
  unfold gammaMeasure
  rw [conv_withDensity_eq_lconvolution hpdf hpdf]
  congr 1
  funext t
  change (∫⁻ x : ℝ, gammaPDF 1 1 x * gammaPDF 1 1 (-x + t)) = gammaPDF 2 1 t
  have hintegrand (x : ℝ) :
      gammaPDF 1 1 x * gammaPDF 1 1 (-x + t) =
        (Icc 0 t).indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-t))) x := by
    rw [add_comm (-x) t, ← sub_eq_add_neg, gammaPDF_one_one_mul_sub]
  simp_rw [hintegrand]
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero]
  by_cases ht : 0 ≤ t
  · rw [gammaPDF_two_one_of_nonneg ht, mul_comm,
      ← ENNReal.ofReal_mul ht]
  · rw [gammaPDF_of_neg (lt_of_not_ge ht), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ht),
      mul_zero]

end HookRH.Archimedean
