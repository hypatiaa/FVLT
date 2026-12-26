import NeonL1

open MeasureTheory Filter Topology Real Complex Mod9Energy

noncomputable section

/-- `band253` is Borel measurable on ℝ. -/
theorem band253_measurable : Measurable band253 := by
  unfold band253
  have hfloor : Measurable (fun t : ℝ => ⌊Real.exp t⌋₊) :=
    Nat.measurable_floor.comp Real.continuous_exp.measurable
  have hWc : Measurable (fun n : ℕ => Wc (A n) (B n) (C n)) :=
    measurable_of_countable _
  have hexp : Measurable (fun t : ℝ => (Real.exp (-t / 2) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2))
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    measurable_const (hexp.mul (hWc.comp hfloor))

theorem band253_aestronglyMeasurable : AEStronglyMeasurable band253 volume :=
  band253_measurable.aestronglyMeasurable

theorem band253_eq_zero_of_neg {t : ℝ} (ht : t < 0) : band253 t = 0 := by
  unfold band253
  split_ifs
  rfl

/-- Exact Laplace transform of the causal oscillation `1_{u ≥ 0} exp(i g u)` for `σ > 0`. -/
theorem causal_osc_laplace {σ : ℝ} (hσ : 0 < σ) (g s : ℝ) :
    (∫ u : ℝ, Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) *
        (if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0)) =
      1 / (((σ : ℂ) + (s : ℂ) * Complex.I) - (g : ℂ) * Complex.I) := by
  set a : ℂ := -(((σ : ℂ) + (s : ℂ) * Complex.I) - (g : ℂ) * Complex.I)
  have ha_re : a.re < 0 := by
    simp [a, hσ]
  have hae : (fun u : ℝ => Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) *
        (if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0)) =ᵐ[volume]
      (Set.Ioi (0 : ℝ)).indicator (fun u : ℝ => Complex.exp (a * (u : ℂ))) := by
    filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 from by simp [ae_iff]] with u hu
    by_cases hpos : 0 < u
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
      have hge : 0 ≤ u := le_of_lt hpos
      split_ifs
      rw [← Complex.exp_add]
      congr 1; simp only [a]; push_cast; ring
    · rw [Set.indicator_of_notMem (fun h => hpos (Set.mem_Ioi.mp h))]
      have hlt : ¬(0 ≤ u) := fun h => hpos (lt_of_le_of_ne h (Ne.symm hu))
      split_ifs
      simp
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioi,
    integral_exp_mul_complex_Ioi ha_re 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, a, one_div, neg_div]
  rw [← inv_neg]
  congr 1; ring

/-- Integrability of `u ↦ if 0 ≤ u then exp (-σ u) else 0` for `σ > 0`. -/
theorem integrable_causal_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : ℝ => if 0 ≤ u then Real.exp (-σ * u) else 0) volume := by
  have ha_re : (-(σ : ℂ)).re < 0 := by simp [hσ]
  have hint_c : IntegrableOn (fun u : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_complex_Ioi ha_re 0
  have hint_ind : Integrable ((Set.Ioi (0 : ℝ)).indicator
      (fun u : ℝ => ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖)) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hint_c.norm
  refine hint_ind.congr ?_
  filter_upwards [show ∀ᵐ u : ℝ, u ≠ 0 from by simp [ae_iff]] with u hu
  by_cases hpos : 0 < u
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hpos)]
    have hge : 0 ≤ u := le_of_lt hpos
    split_ifs
    rw [show -(σ : ℂ) * (u : ℂ) = ((-σ * u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  · rw [Set.indicator_of_notMem (fun h => hpos (Set.mem_Ioi.mp h))]
    have hlt : ¬(0 ≤ u) := fun h => hpos (lt_of_le_of_ne h (Ne.symm hu))
    split_ifs
    rfl

/-- General damped Fubini identity for any causal, measurable, bounded function `f : ℝ → ℂ`. -/
theorem damped_fubini {f : ℝ → ℂ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_causal : ∀ u < 0, f u = 0)
    {B : ℝ} (hf_bdd : ∀ u, ‖f u‖ ≤ B)
    {σ : ℝ} (hσ : 0 < σ) (Y : ℝ) :
    (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) * (Complex.exp (-(σ : ℂ) * (u : ℂ)) * f u)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
            (∫ u : ℝ, Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u) := by
  have hsub : ∀ u : ℝ, (kerFixed253 (Y - u) : ℂ) * (Complex.exp (-(σ : ℂ) * (u : ℂ)) * f u) =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
            (Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u) := by
    intro u
    rw [← kerFixed253_invFourier_Icc (Y - u), mul_assoc, ← integral_mul_const]
    congr 1
    congr 1; ext s
    have hexp : Complex.exp (↑(s * (Y - u)) * Complex.I) * Complex.exp (-(σ : ℂ) * (u : ℂ)) =
        Complex.exp (↑(s * Y) * Complex.I) *
          Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc (win253 (s / 120) : ℂ) * Complex.exp (↑(s * (Y - u)) * Complex.I) *
            (Complex.exp (-(σ : ℂ) * (u : ℂ)) * f u)
        = (win253 (s / 120) : ℂ) *
            (Complex.exp (↑(s * (Y - u)) * Complex.I) * Complex.exp (-(σ : ℂ) * (u : ℂ))) * f u := by
          ring
      _ = (win253 (s / 120) : ℂ) *
            (Complex.exp (↑(s * Y) * Complex.I) *
              Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ))) * f u := by
          rw [hexp]
      _ = Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
            (Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u) := by
          ring
  simp_rw [hsub]
  rw [integral_const_mul]
  congr 1
  set μs : Measure ℝ := volume.restrict (Set.Icc (-120 : ℝ) 120)
  have hprod_int : Integrable (Function.uncurry fun u s : ℝ =>
      Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
        (Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u))
      (volume.prod μs) := by
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((win253_continuous.comp (continuous_id.div_const 120)).continuousOn
        (s := Set.Icc (-120 : ℝ) 120))
    have hdom_u : Integrable (fun u : ℝ => max B 0 * (if 0 ≤ u then Real.exp (-σ * u) else 0)) volume :=
      (integrable_causal_exp_neg hσ).const_mul (max B 0)
    have hdom_s : Integrable (fun _ : ℝ => max Mw 0) μs :=
      integrable_const (max Mw 0)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (max B 0 * (if 0 ≤ p.1 then Real.exp (-σ * p.1) else 0)) * max Mw 0) (volume.prod μs) :=
      hdom_u.mul_prod hdom_s
    have hmeas_cont : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (↑(p.2 * Y) * Complex.I) * (win253 (p.2 / 120) : ℂ) *
          Complex.exp (-((σ : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ))) := by
      have h1 : Continuous (fun p : ℝ × ℝ => Complex.exp (↑(p.2 * Y) * Complex.I)) := by fun_prop
      have h2 : Continuous (fun p : ℝ × ℝ => (win253 (p.2 / 120) : ℂ)) :=
        Complex.continuous_ofReal.comp (win253_continuous.comp (continuous_snd.div_const 120))
      have h3 : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-((σ : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ))) := by fun_prop
      exact (h1.mul h2).mul h3
    have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1) (volume.prod μs) :=
      hf_meas.comp_fst
    have hmeas : AEStronglyMeasurable (Function.uncurry fun u s : ℝ =>
        Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
          (Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u))
        (volume.prod μs) := by
      have heq : (Function.uncurry fun u s : ℝ =>
          Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
            (Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * f u)) =
          fun p : ℝ × ℝ =>
            (Complex.exp (↑(p.2 * Y) * Complex.I) * (win253 (p.2 / 120) : ℂ) *
              Complex.exp (-((σ : ℂ) + (p.2 : ℂ) * Complex.I) * (p.1 : ℂ))) * f p.1 := by
        ext ⟨u, s⟩; simp only [Function.uncurry_apply_pair]; ring
      rw [heq]
      exact hmeas_cont.aestronglyMeasurable.mul hmeas_f
    refine hdom.mono' hmeas ?_
    have hae_s : ∀ᵐ p : ℝ × ℝ ∂(volume.prod μs), p.2 ∈ Set.Icc (-120 : ℝ) 120 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae_s] with ⟨u, s⟩ hs
    simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
    have hw_bd : ‖win253 (s / 120)‖ ≤ max Mw 0 := le_trans (hMw s hs) (le_max_left _ _)
    have hexp_norm : ‖Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ))‖ =
        Real.exp (-σ * u) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re, Complex.add_re, Complex.mul_im]
    rw [hexp_norm]
    by_cases hu : 0 ≤ u
    · split_ifs
      have hfu : ‖f u‖ ≤ max B 0 := le_trans (hf_bdd u) (le_max_left _ _)
      have hexp_nn : 0 ≤ Real.exp (-σ * u) := le_of_lt (Real.exp_pos _)
      have hMw0 : 0 ≤ max Mw 0 := le_max_right _ _
      calc ‖win253 (s / 120)‖ * (Real.exp (-σ * u) * ‖f u‖)
          ≤ max Mw 0 * (Real.exp (-σ * u) * max B 0) := by gcongr
        _ = max B 0 * Real.exp (-σ * u) * max Mw 0 := by ring
    · push Not at hu
      rw [hf_causal u hu, norm_zero, mul_zero, mul_zero]
      split_ifs
      · linarith
      · simp
  rw [integral_integral_swap hprod_int]
  congr 1; ext s
  rw [integral_const_mul]

/-- Damped split identity for `0 < σ ≤ 1/4` and any `Y : ℝ`. -/
theorem damped_split253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (H : ℂ → ℂ) (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ |z.im| ≤ 120})
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 / 4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ) * Complex.I))
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 4) (Y : ℝ) :
    (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) * (Complex.exp (-(σ : ℂ) * (u : ℂ)) * band253 u)) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) *
            ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I))) +
      ∑ k, r k *
        (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
          (Complex.exp (-(σ : ℂ) * (u : ℂ)) *
            (if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0))) := by
  obtain ⟨B, hB⟩ := bounded
  rw [damped_fubini band253_aestronglyMeasurable (fun u hu => band253_eq_zero_of_neg hu) hB hσ0 Y]
  have hpoles_on : ∀ s ∈ Set.Icc (-120 : ℝ) 120,
      (∫ u : ℝ, Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * band253 u) =
        H ((σ : ℂ) + (s : ℂ) * Complex.I) +
        ∑ k, r k / (((σ : ℂ) + (s : ℂ) * Complex.I) - (γ k : ℂ) * Complex.I) := by
    intro s hs
    have hz_re_pos : 0 < ((σ : ℂ) + (s : ℂ) * Complex.I).re := by simp [hσ0]
    have hz_re_le : ((σ : ℂ) + (s : ℂ) * Complex.I).re ≤ 1 / 4 := by simp; linarith
    have hz_im : |((σ : ℂ) + (s : ℂ) * Complex.I).im| ≤ 120 := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr hs
    exact poles _ hz_re_pos hz_re_le hz_im
  have hcongr : (∫ s in Set.Icc (-120 : ℝ) 120,
      Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
        (∫ u : ℝ, Complex.exp (-((σ : ℂ) + (s : ℂ) * Complex.I) * (u : ℂ)) * band253 u)) =
      ∫ s in Set.Icc (-120 : ℝ) 120,
        (Complex.exp (↑(s * Y) * Complex.I) *
          ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I)) +
        ∑ k, r k * (Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
          (1 / (((σ : ℂ) + (s : ℂ) * Complex.I) - (γ k : ℂ) * Complex.I)))) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    dsimp only
    rw [hpoles_on s hs, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl; intro k _; ring
  rw [hcongr]
  have hcont_H : ContinuousOn (fun s : ℝ =>
      Complex.exp (↑(s * Y) * Complex.I) *
        ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I)))
      (Set.Icc (-120 : ℝ) 120) := by
    have hmap : Set.MapsTo (fun s : ℝ => (σ : ℂ) + (s : ℂ) * Complex.I)
        (Set.Icc (-120 : ℝ) 120) {z | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ |z.im| ≤ 120} := by
      intro s hs
      refine ⟨by simp [le_of_lt hσ0], by simp; linarith, ?_⟩
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr hs
    have hH_s : ContinuousOn (fun s : ℝ => H ((σ : ℂ) + (s : ℂ) * Complex.I))
        (Set.Icc (-120 : ℝ) 120) :=
      hc.comp (by fun_prop) hmap
    exact (Continuous.continuousOn (by fun_prop)).mul
      ((Continuous.continuousOn (Complex.continuous_ofReal.comp
        (win253_continuous.comp (continuous_id.div_const 120)))).mul hH_s)
  have hint_H : IntegrableOn (fun s : ℝ =>
      Complex.exp (↑(s * Y) * Complex.I) *
        ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I)))
      (Set.Icc (-120 : ℝ) 120) volume :=
    hcont_H.integrableOn_Icc
  have hint_pole : ∀ k : Fin 158, IntegrableOn (fun s : ℝ =>
      r k * (Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
        (1 / (((σ : ℂ) + (s : ℂ) * Complex.I) - (γ k : ℂ) * Complex.I))))
      (Set.Icc (-120 : ℝ) 120) volume := by
    intro k
    have hne : ∀ s ∈ Set.Icc (-120 : ℝ) 120,
        ((σ : ℂ) + (s : ℂ) * Complex.I) - (γ k : ℂ) * Complex.I ≠ 0 := by
      intro s _ h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    have hcont_k : ContinuousOn (fun s : ℝ =>
        r k * (Complex.exp (↑(s * Y) * Complex.I) * (win253 (s / 120) : ℂ) *
          (1 / (((σ : ℂ) + (s : ℂ) * Complex.I) - (γ k : ℂ) * Complex.I))))
        (Set.Icc (-120 : ℝ) 120) := by
      refine continuousOn_const.mul (((Continuous.continuousOn (by fun_prop)).mul
        (Continuous.continuousOn (Complex.continuous_ofReal.comp
          (win253_continuous.comp (continuous_id.div_const 120))))).mul ?_)
      exact continuousOn_const.div (Continuous.continuousOn (by fun_prop)) hne
    exact hcont_k.integrableOn_Icc
  rw [integral_add hint_H (integrable_finsetSum _ (fun k _ => hint_pole k)),
    integral_finsetSum _ (fun k _ => hint_pole k), mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hmeas_osc : AEStronglyMeasurable
      (fun u : ℝ => if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0) volume :=
    (Measurable.ite (measurableSet_le measurable_const measurable_id)
      (by fun_prop) measurable_const).aestronglyMeasurable
  have hbdd_osc : ∀ u : ℝ, ‖if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0‖ ≤ 1 := by
    intro u
    split_ifs
    · exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
    · simp
  have hfub := damped_fubini hmeas_osc (fun u hu => by simp [not_le.mpr hu]) hbdd_osc hσ0 Y
  rw [hfub]
  simp_rw [causal_osc_laplace hσ0 (γ k)]
  rw [integral_const_mul]
  ring

/-- Dominated convergence for the LHS damped convolution as `σ → 0⁺`. -/
theorem tendsto_damped_conv253 (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B) (Y : ℝ) :
    Tendsto (fun σ : ℝ =>
        ∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) * (Complex.exp (-(σ : ℂ) * (u : ℂ)) * band253 u))
      (𝓝[>] (0 : ℝ)) (𝓝 (conv253 Y)) := by
  obtain ⟨B, hB⟩ := bounded
  rw [← convFixed253 Y]
  set bound : ℝ → ℝ := fun u => kerFixed253 (Y - u) * max B 0
  have hbound_int : Integrable bound volume :=
    (kerFixed253_integrable.comp_sub_left Y).mul_const (max B 0)
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun σ => ?_
    have h1 : AEStronglyMeasurable (fun u : ℝ => (kerFixed253 (Y - u) : ℂ)) volume :=
      (Complex.continuous_ofReal.comp
        (kerFixed253_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun u : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) volume :=
      (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ)))).aestronglyMeasurable
    exact h1.mul (h2.mul band253_aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards with u
    have hσ_pos : 0 < σ := Set.mem_Ioi.mp hσ
    by_cases hu : 0 ≤ u
    · simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (kerFixed253_nonneg _)]
      have hexp : ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ ≤ 1 := by
        rw [show -(σ : ℂ) * (u : ℂ) = ((-σ * u : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.exp_le_one_iff]
        nlinarith
      have hfu : ‖band253 u‖ ≤ max B 0 := le_trans (hB u) (le_max_left _ _)
      have hker_nn : 0 ≤ kerFixed253 (Y - u) := kerFixed253_nonneg _
      have hB_nn : 0 ≤ max B 0 := le_max_right _ _
      calc kerFixed253 (Y - u) * (‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ * ‖band253 u‖)
          ≤ kerFixed253 (Y - u) * (1 * max B 0) := by gcongr
        _ = bound u := by simp [bound]
    · push Not at hu
      rw [band253_eq_zero_of_neg hu, mul_zero, mul_zero, norm_zero]
      exact mul_nonneg (kerFixed253_nonneg _) (le_max_right _ _)
  · filter_upwards with u
    have hlim : Tendsto (fun σ : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun σ : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := tendsto_const_nhds (x := (kerFixed253 (Y - u) : ℂ)).mul
      (hlim.mul (tendsto_const_nhds (x := band253 u)))
    rwa [one_mul] at hmul

/-- Dominated convergence for each damped pole convolution as `σ → 0⁺`. -/
theorem tendsto_damped_pole253 (g Y : ℝ) :
    Tendsto (fun σ : ℝ =>
        ∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
          (Complex.exp (-(σ : ℂ) * (u : ℂ)) *
            (if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
        (if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0))) := by
  set bound : ℝ → ℝ := fun u => kerFixed253 (Y - u)
  have hbound_int : Integrable bound volume := kerFixed253_integrable.comp_sub_left Y
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
  · refine Eventually.of_forall fun σ => ?_
    have h1 : AEStronglyMeasurable (fun u : ℝ => (kerFixed253 (Y - u) : ℂ)) volume :=
      (Complex.continuous_ofReal.comp
        (kerFixed253_continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun u : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) volume :=
      (by fun_prop : Continuous (fun u : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ)))).aestronglyMeasurable
    have h3 : AEStronglyMeasurable
        (fun u : ℝ => if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0) volume :=
      (Measurable.ite (measurableSet_le measurable_const measurable_id)
        (by fun_prop) measurable_const).aestronglyMeasurable
    exact h1.mul (h2.mul h3)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards with u
    have hσ_pos : 0 < σ := Set.mem_Ioi.mp hσ
    have hker_nn : 0 ≤ kerFixed253 (Y - u) := kerFixed253_nonneg _
    by_cases hu : 0 ≤ u
    · split_ifs
      simp only [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hker_nn, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp : ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ ≤ 1 := by
        rw [show -(σ : ℂ) * (u : ℂ) = ((-σ * u : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_ofReal, Real.exp_le_one_iff]
        nlinarith
      calc kerFixed253 (Y - u) * ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖
          ≤ kerFixed253 (Y - u) * 1 := by gcongr
        _ = bound u := by simp [bound]
    · split_ifs
      simp only [mul_zero, norm_zero]
      exact hker_nn
  · filter_upwards with u
    have hlim : Tendsto (fun σ : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun σ : ℝ => Complex.exp (-(σ : ℂ) * (u : ℂ))) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hmul := tendsto_const_nhds (x := (kerFixed253 (Y - u) : ℂ)).mul
      (hlim.mul (tendsto_const_nhds (x := if 0 ≤ u then Complex.exp (↑(g * u) * Complex.I) else 0)))
    rwa [one_mul] at hmul

/-- Dominated convergence for the compact remainder trace as `σ → 0⁺`. -/
theorem tendsto_damped_remainder253 (H : ℂ → ℂ)
    (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ |z.im| ≤ 120}) (Y : ℝ) :
    Tendsto (fun σ : ℝ =>
        ∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) *
            ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in Set.Icc (-120 : ℝ) 120,
        Complex.exp (↑(s * Y) * Complex.I) *
          ((win253 (s / 120) : ℂ) * H ((s : ℂ) * Complex.I)))) := by
  set K : Set ℂ := {z | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ |z.im| ≤ 120}
  have hK_compact : IsCompact K := by
    have hbox : K = Complex.equivRealProdCLM ⁻¹'
        (Set.Icc (0 : ℝ) (1 / 4) ×ˢ Set.Icc (-120 : ℝ) 120) := by
      ext z
      simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
        Complex.equivRealProdCLM_apply, abs_le]
      tauto
    rw [hbox]
    exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨MH, hMH⟩ := hK_compact.exists_bound_of_continuousOn hc
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((win253_continuous.comp (continuous_id.div_const 120)).continuousOn
      (s := Set.Icc (-120 : ℝ) 120))
  set M : ℝ := max Mw 0 * max MH 0
  have hbound_int : Integrable (fun _ : ℝ => M) (volume.restrict (Set.Icc (-120 : ℝ) 120)) :=
    integrable_const M
  have hIoc_mem : Set.Ioc (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) :=
    Ioc_mem_nhdsGT (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ hbound_int ?_
  · filter_upwards [hIoc_mem] with σ hσ
    have hmap : Set.MapsTo (fun s : ℝ => (σ : ℂ) + (s : ℂ) * Complex.I)
        (Set.Icc (-120 : ℝ) 120) K := by
      intro s hs
      refine ⟨by simp [le_of_lt hσ.1], by simp; linarith [hσ.2], ?_⟩
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr hs
    have hcont : ContinuousOn (fun s : ℝ =>
        Complex.exp (↑(s * Y) * Complex.I) *
          ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I)))
        (Set.Icc (-120 : ℝ) 120) :=
      (Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (Complex.continuous_ofReal.comp
          (win253_continuous.comp (continuous_id.div_const 120)))).mul
          (hc.comp (by fun_prop) hmap))
    exact hcont.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [hIoc_mem] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hzK : (σ : ℂ) + (s : ℂ) * Complex.I ∈ K := by
      refine ⟨by simp [le_of_lt hσ.1], by simp; linarith [hσ.2], ?_⟩
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact abs_le.mpr hs
    have hw : ‖win253 (s / 120)‖ ≤ max Mw 0 := le_trans (hMw s hs) (le_max_left _ _)
    have hh : ‖H ((σ : ℂ) + (s : ℂ) * Complex.I)‖ ≤ max MH 0 :=
      le_trans (hMH _ hzK) (le_max_left _ _)
    exact mul_le_mul hw hh (norm_nonneg _) (le_max_right _ _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hz0 : (s : ℂ) * Complex.I ∈ K := by
      refine ⟨by simp, by norm_num, ?_⟩
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact abs_le.mpr hs
    have hpath : Tendsto (fun σ : ℝ => (σ : ℂ) + (s : ℂ) * Complex.I)
        (𝓝[>] (0 : ℝ)) (𝓝[K] ((s : ℂ) * Complex.I)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc' : Continuous (fun σ : ℝ => (σ : ℂ) + (s : ℂ) * Complex.I) := by fun_prop
        simpa using (hc'.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hIoc_mem] with σ hσ
        refine ⟨by simp [le_of_lt hσ.1], by simp; linarith [hσ.2], ?_⟩
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
        exact abs_le.mpr hs
    have hH_lim : Tendsto (fun σ : ℝ => H ((σ : ℂ) + (s : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (H ((s : ℂ) * Complex.I))) :=
      (hc _ hz0).tendsto.comp hpath
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul hH_lim)

/-- Final L2 split theorem matching the `split` hypothesis of `Assembly253.coordinatesFinal253`. -/
theorem split253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (H : ℂ → ℂ) (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1 / 4 ∧ |z.im| ≤ 120})
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1 / 4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ) * Complex.I)) (Y : ℝ) :
    conv253 Y =
      (2 * (Real.pi : ℂ))⁻¹ *
        (∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) * ((win253 (s / 120) : ℂ) * H ((s : ℂ) * Complex.I))) +
      ∑ k, r k *
        (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
          (if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0)) := by
  have h1 := tendsto_damped_conv253 bounded Y
  have h2 : Tendsto (fun σ : ℝ =>
        (2 * (Real.pi : ℂ))⁻¹ *
          (∫ s in Set.Icc (-120 : ℝ) 120,
            Complex.exp (↑(s * Y) * Complex.I) *
              ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I))) +
        ∑ k, r k *
          (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
            (Complex.exp (-(σ : ℂ) * (u : ℂ)) *
              (if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2 * (Real.pi : ℂ))⁻¹ *
        (∫ s in Set.Icc (-120 : ℝ) 120,
          Complex.exp (↑(s * Y) * Complex.I) * ((win253 (s / 120) : ℂ) * H ((s : ℂ) * Complex.I))) +
        ∑ k, r k *
          (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
            (if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0)))) :=
    ((tendsto_damped_remainder253 H hc Y).const_mul _).add
      (tendsto_finsetSum Finset.univ fun k _ => (tendsto_damped_pole253 (γ k) Y).const_mul (r k))
  have h1' : Tendsto (fun σ : ℝ =>
        (2 * (Real.pi : ℂ))⁻¹ *
          (∫ s in Set.Icc (-120 : ℝ) 120,
            Complex.exp (↑(s * Y) * Complex.I) *
              ((win253 (s / 120) : ℂ) * H ((σ : ℂ) + (s : ℂ) * Complex.I))) +
        ∑ k, r k *
          (∫ u : ℝ, (kerFixed253 (Y - u) : ℂ) *
            (Complex.exp (-(σ : ℂ) * (u : ℂ)) *
              (if 0 ≤ u then Complex.exp (↑(γ k * u) * Complex.I) else 0))))
      (𝓝[>] (0 : ℝ)) (𝓝 (conv253 Y)) := by
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with σ hσ
    exact damped_split253 r γ bounded H hc poles hσ.1 hσ.2 Y
  exact tendsto_nhds_unique h1' h2

#print axioms band253_measurable
#print axioms damped_fubini
#print axioms damped_split253
#print axioms split253

end
