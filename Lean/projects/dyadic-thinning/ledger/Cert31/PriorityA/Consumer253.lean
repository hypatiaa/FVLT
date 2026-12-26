import CubicIngham253
open MeasureTheory Filter Topology Complex
noncomputable section
def k253 (Y u : ℝ) := kerFixed253 (Y-u)
def bx253 (u : ℝ) := Real.sqrt 2 * (band253 u).re
def by253 (u : ℝ) := Real.sqrt 2 * (band253 u).im

theorem normK253 (Y : ℝ) : (∫ u : ℝ, k253 Y u) = 1 := by
  unfold k253
  rw [integral_sub_left_eq_self]
  have h := kerFixed253_fourier 0
  apply ofReal_injective
  simpa [win253,integral_complex_ofReal] using h

theorem tailK253 (U : ℝ) : ∀ η > (0:ℝ), ∃ N : ℝ, ∀ Y ≥ N,
    (∫ u : ℝ, if u < U then k253 Y u else 0) ≤ η := by
  have h : Tendsto (fun Y : ℝ => ∫ t : ℝ, if Y-t < U then kerFixed253 t else 0)
      atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ kerFixed253_integrable.norm ?_
    · filter_upwards with Y
      exact (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
        kerFixed253_continuous.measurable measurable_const).aestronglyMeasurable
    · filter_upwards with Y
      filter_upwards with t
      split <;> simp
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (U+t)] with Y hy
      simp [show ¬Y-t < U by linarith]
  rw [integral_zero] at h
  intro η hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hη))
  refine ⟨N,fun Y hY => ?_⟩
  rw [← integral_sub_left_eq_self _ volume Y]
  simpa only [k253,sub_sub_cancel] using (hN Y hY).le

set_option maxHeartbeats 800000 in
theorem applyIngham253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (inside : ∀ k, |γ k| < 120)
    (H : ℂ → ℂ) (hc : ContinuousOn H rect253)
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*I))
    (y M : ℝ) (hM : 0 ≤ M) (hw : M < 2 * normSq (wave253 r γ y)) :
    ∀ U : ℝ, ∃ u : ℝ, U ≤ u ∧ M < (bx253 u)^2 + (by253 u)^2 := by
  intro U
  have ha := cubicIngham r γ bounded inside H hc poles
  obtain ⟨B,hB⟩ := bounded
  let C := Real.sqrt 2 * B
  have hx : ∀ u, ‖bx253 u‖ ≤ C := fun u => by
    rw [bx253,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (hB u)) (Real.sqrt_nonneg _)
  have hy : ∀ u, ‖by253 u‖ ≤ C := fun u => by
    rw [by253,norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans (hB u)) (Real.sqrt_nonneg _)
  have mx : Measurable bx253 := measurable_const.mul (continuous_re.measurable.comp bandMeas253)
  have my : Measurable by253 := measurable_const.mul (continuous_im.measurable.comp bandMeas253)
  have ki (Y : ℝ) : Integrable (k253 Y) := kerFixed253_integrable.comp_sub_left Y
  have hs (f : ℝ → ℝ) (hf : ∀ u, ‖f u‖ ≤ C) (u : ℝ) : ‖f u ^ 2‖ ≤ C^2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hf u) _
  refine Mod9Energy.eventual_exceedance_of_ingham
    (fun k => (win253 (γ k/120) : ℂ) * r k) γ y M (C^2+C^2) hM (by positivity) hw
    volume k253 bx253 by253 U (fun _ _ => kerFixed253_nonneg _) ki normK253
    (fun Y => (ki Y).mul_bdd mx.aestronglyMeasurable (Eventually.of_forall hx))
    (fun Y => (ki Y).mul_bdd my.aestronglyMeasurable (Eventually.of_forall hy))
    (fun Y => (ki Y).mul_bdd (mx.pow_const 2).aestronglyMeasurable (Eventually.of_forall (hs _ hx)))
    (fun Y => (ki Y).mul_bdd (my.pow_const 2).aestronglyMeasurable (Eventually.of_forall (hs _ hy)))
    ?_ ?_ ?_ (tailK253 U)
  · intro Y
    apply ((ki Y).indicator (measurableSet_Iio (a := U))).congr
    filter_upwards with u
    by_cases h : u < U <;> simp [Set.indicator,h]
  · intro u _
    exact add_le_add ((le_abs_self _).trans (hs _ hx u)) ((le_abs_self _).trans (hs _ hy u))
  · intro δ hd
    obtain ⟨N,hN⟩ := ha δ hd
    refine ⟨N,fun Y hY => ?_⟩
    have ci := (ki Y).ofReal.mul_bdd bandMeas253.aestronglyMeasurable (Eventually.of_forall hB)
    have hh := hN Y hY
    have hr : (∫ u : ℝ, ((k253 Y u : ℂ)*band253 u).re) = (conv253 Y).re := by rw [← convFixed253]; exact integral_re ci
    have hj : (∫ u : ℝ, ((k253 Y u : ℂ)*band253 u).im) = (conv253 Y).im := by rw [← convFixed253]; exact integral_im ci
    rw [← hr, ← hj, ← integral_const_mul, ← integral_const_mul] at hh
    simpa only [k253,bx253,by253,wave253,Complex.mul_re,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero,mul_left_comm] using hh
#print axioms applyIngham253
