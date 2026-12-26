import KernelFixed253
open MeasureTheory Filter Topology Complex
noncomputable section

theorem traceDecay253 (f : ℝ → ℂ) :
    Tendsto (fun Y : ℝ => ∫ t : ℝ, exp (↑(t*Y) * I) * f t) atTop (𝓝 0) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have ht : Tendsto (fun Y : ℝ => -(Y/(2*Real.pi))) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    apply (tendsto_id.atTop_div_const hp).congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with Y h
    simp [Real.norm_eq_abs,abs_of_nonneg h]
  apply ((Real.tendsto_integral_exp_smul_cocompact f).comp ht).congr'
  filter_upwards with Y
  simp only [Function.comp_apply]
  apply integral_congr_ae
  filter_upwards with t
  rw [Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
  congr 2
  push_cast
  field_simp

def remainder253 (H : ℂ → ℂ) (Y : ℝ) :=
  ∫ t in Set.Icc (-120 : ℝ) 120, exp (↑(t*Y)*I) * ((win253 (t/120) : ℂ) * H (↑t*I))
theorem remainderDecay253 (H : ℂ → ℂ) : Tendsto (remainder253 H) atTop (𝓝 0) := by
  apply (traceDecay253 ((Set.Icc (-120 : ℝ) 120).indicator
    (fun t => (win253 (t/120) : ℂ) * H (↑t*I)))).congr'
  filter_upwards with Y
  unfold remainder253
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Set.Icc (-120 : ℝ) 120 <;> simp [Set.indicator, ht]
#print axioms remainderDecay253
