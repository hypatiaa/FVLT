import KernelFixed253
open MeasureTheory Filter Topology Complex
noncomputable section
def osc253 (g t : ℝ) := exp (↑(g*t) * I)
def poleConv253 (g Y : ℝ) : ℂ :=
  ∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * (if 0 ≤ u then osc253 g u else 0)
def mode253 (g t : ℝ) := (kerFixed253 t : ℂ) * osc253 g (-t)
theorem poleShift253 (g Y : ℝ) :
    poleConv253 g Y = osc253 g Y * ∫ t in Set.Iic Y, mode253 g t := by
  unfold poleConv253
  rw [← integral_sub_left_eq_self _ volume Y, ← integral_indicator measurableSet_Iic,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [sub_sub_cancel]
  by_cases ht : t ≤ Y
  · rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht), ite_eq_left (sub_nonneg.mpr ht)]
    unfold mode253 osc253
    rw [show (↑(g*(Y-t)) : ℂ)*I = ↑(g*Y)*I + ↑(g*(-t))*I by push_cast; ring, exp_add]
    ring
  · rw [Set.indicator_of_notMem (mt Set.mem_Iic.mp ht), ite_eq_right (mt sub_nonneg.mp ht)]
    simp

theorem poleLimit253 (g : ℝ) (hk : Integrable kerFixed253)
    (hf : (∫ t : ℝ, mode253 g t) = (win253 (g/120) : ℂ)) :
    Tendsto (fun Y => poleConv253 g Y - osc253 g Y * ↑(win253 (g/120))) atTop (𝓝 0) := by
  have hi : Integrable (mode253 g) := by
    apply hk.ofReal.mul_bdd (c := 1) (by unfold osc253; fun_prop)
    filter_upwards with t
    exact le_of_eq (norm_exp_ofReal_mul_I _)
  have lim : Tendsto (fun Y => ∫ t in Set.Iic Y, mode253 g t) atTop (𝓝 ↑(win253 (g/120))) := by
    simp_rw [← hf, ← integral_indicator measurableSet_Iic]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖mode253 g t‖)
    · exact Eventually.of_forall fun _ => (hi.indicator measurableSet_Iic).aestronglyMeasurable
    · filter_upwards with Y
      filter_upwards with t
      by_cases h : t ≤ Y <;> simp [Set.indicator,h]
    · exact hi.norm
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop t] with Y h
      simp [h]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [poleShift253, ← mul_sub, norm_mul,osc253,norm_exp_ofReal_mul_I,one_mul] using
    (tendsto_iff_norm_sub_tendsto_zero.mp lim)
#print axioms poleLimit253
