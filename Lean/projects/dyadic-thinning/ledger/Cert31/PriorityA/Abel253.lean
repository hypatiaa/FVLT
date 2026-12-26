import Swap253
open MeasureTheory Filter Topology Complex
noncomputable section
theorem abel253 (b : ℝ → ℂ) (hm : Measurable b) (h0 : ∀ u, u < 0 → b u = 0)
    (B : ℝ) (hb : ∀ u, ‖b u‖ ≤ B) (hk : Integrable kerFixed253) (hi : inv253) (Y : ℝ) :
    Tendsto (fun s => invTwoPi253 * spec253 Y s (lv253 b)) damp253
      (𝓝 (∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * b u)) := by
  have hd (s : ℝ) (hs : 0 < s) : Integrable (dampFn253 s b) := by
    have he : IntegrableOn (fun u : ℝ => Real.exp (-s*u)) (Set.Ici 0) :=
      (integrableOn_Ici_iff_integrableOn_Ioi).mpr (integrableOn_exp_mul_Ioi (by linarith) 0)
    apply ((integrable_indicator_iff measurableSet_Ici).mpr he).mul_const B |>.mono'
    · unfold dampFn253; fun_prop
    · filter_upwards with u
      by_cases hu : 0 ≤ u
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hu)]
        simp only [dampFn253,norm_mul,norm_real,Real.norm_eq_abs,Real.abs_exp]
        exact mul_le_mul_of_nonneg_left (hb u) (Real.exp_pos _).le
      · simp [Set.indicator, hu, dampFn253, h0 u (lt_of_not_ge hu)]
  have he : ∀ᶠ s in damp253, 0 < s := mem_of_superset self_mem_nhdsWithin (fun _ h => h.1)
  suffices h : Tendsto (fun s => ∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * dampFn253 s b u)
      damp253 (𝓝 (∫ u : ℝ, (kerFixed253 (Y-u) : ℂ) * b u)) by
    apply h.congr'
    filter_upwards [he] with s hs
    exact (swap253 b Y s (hd s hs) hi).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖kerFixed253 (Y-u)‖ * B) ?_ ?_ ?_ ?_
  · filter_upwards [he] with s hs
    exact (hk.comp_sub_left Y).ofReal.aestronglyMeasurable.mul (hd s hs).aestronglyMeasurable
  · filter_upwards [he] with s hs
    filter_upwards with u
    rw [norm_mul,norm_real]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hu : 0 ≤ u
    · rw [dampFn253,norm_mul,norm_real,Real.norm_eq_abs,Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu))).trans (hb u)
    · simpa [dampFn253,h0 u (lt_of_not_ge hu)] using hb u
  · exact (hk.comp_sub_left Y).norm.mul_const B
  · filter_upwards with u
    have ht : Continuous (fun s : ℝ => (kerFixed253 (Y-u) : ℂ) * dampFn253 s b u) := by
      unfold dampFn253; fun_prop
    simpa only [dampFn253,neg_zero,zero_mul,Real.exp_zero,ofReal_one,one_mul] using (ht.continuousWithinAt (x := 0) (s := Set.Ioc 0 (1/4))).tendsto
#print axioms abel253
