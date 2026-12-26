import Abel253
open MeasureTheory Filter Topology Complex
noncomputable section
theorem bandMeas253 : Measurable band253 := by
  have h : Measurable (fun n : ℕ => Mod9Energy.Wc (Mod9Energy.A n) (Mod9Energy.B n) (Mod9Energy.C n)) :=
    measurable_of_countable _
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.mul (by fun_prop) (h.comp (by fun_prop : Measurable (fun t : ℝ => ⌊Real.exp t⌋₊))))

theorem causalAbel253 (hk : Integrable kerFixed253) (hi : inv253) (Y g : ℝ) :
    Tendsto (fun s => invTwoPi253 * spec253 Y s (resolvent253 g)) damp253 (𝓝 (poleConv253 g Y)) := by
  have hm : Measurable (causal253 g) := by
    unfold causal253 osc253
    exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) measurable_const
  have hb : ∀ u, ‖causal253 g u‖ ≤ 1 := by
    intro u
    unfold causal253 osc253
    split
    · exact (norm_exp_ofReal_mul_I _).le
    · simp
  apply (abel253 (causal253 g) hm (fun u hu => by simp [causal253, not_le.mpr hu]) 1 hb hk hi Y).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  congr 1
  unfold spec253
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [lv253]
  rw [lapCausal253 _ _ (by simpa using hs.1)]

theorem analyticReduction253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (inside : ∀ k, |γ k| < 120)
    (H : ℂ → ℂ) (hc : ContinuousOn H rect253)
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*I))
    (hk : Integrable kerFixed253) (hi : inv253)
    (hf : ∀ g : ℝ, |g| < 120 → (∫ t : ℝ, mode253 g t) = (win253 (g/120) : ℂ)) :
    Tendsto (fun Y => conv253 Y - wave253 r γ Y) atTop (𝓝 0) := by
  apply assemble253 r γ H hk (fun k => hf _ (inside k))
  apply bridge253 r γ H hc poles _ (causalAbel253 hk hi)
  obtain ⟨B,hB⟩ := bounded
  intro Y
  rw [← convFixed253]
  exact abel253 band253 bandMeas253 (fun u hu => by simp [band253,hu]) B hB hk hi Y
#print axioms analyticReduction253
