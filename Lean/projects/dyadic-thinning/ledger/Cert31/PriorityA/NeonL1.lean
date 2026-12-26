import KernelFixed253

open MeasureTheory Filter Topology Real Complex
open scoped FourierTransform

noncomputable section

/-- Half-cosine window on [-1/2, 1/2], continuous on all of ℝ. -/
def phi253 (v : ℝ) : ℝ :=
  if |v| ≤ 1 / 2 then Real.cos (Real.pi * v) else 0

theorem phi253_continuous : Continuous phi253 := by
  unfold phi253
  apply Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
  intro v hv
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hv with h | h
  · rw [h, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  · rw [h, mul_neg, Real.cos_neg, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]

theorem phi253_even (v : ℝ) : phi253 (-v) = phi253 v := by
  simp [phi253, abs_neg, mul_neg, Real.cos_neg]

theorem phi253_eq_zero_of_gt {v : ℝ} (hv : 1 / 2 < |v|) : phi253 v = 0 := by
  unfold phi253
  exact ite_eq_right (fun h => absurd h (not_le.mpr hv))

theorem phi253_eq_cos_of_le {v : ℝ} (hv : |v| ≤ 1 / 2) : phi253 v = Real.cos (Real.pi * v) := by
  unfold phi253
  split_ifs with h
  · rfl
  · exact absurd hv h

theorem win253_continuous : Continuous win253 := by
  unfold win253
  apply Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
  intro u hu
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hu with h | h
  · rw [h]; simp
  · rw [h]; simp

theorem win253_even (u : ℝ) : win253 (-u) = win253 u := by
  simp [win253, abs_neg, mul_neg, Real.cos_neg]

theorem win253_eq_zero_of_gt {u : ℝ} (hu : 1 < |u|) : win253 u = 0 := by
  unfold win253
  exact ite_eq_right (fun h => absurd h (not_le.mpr hu))

/-- The real half-cosine Fourier integral F(t) = ∫_{-1/2}^{1/2} cos(π v) cos(120 t v) dv. -/
def halfCosInt (t : ℝ) : ℝ :=
  ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (Real.pi * v) * Real.cos (120 * t * v)

theorem halfCosInt_continuous : Continuous halfCosInt := by
  unfold halfCosInt
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) (-1 / 2) (1 / 2)

theorem halfCosInt_even (t : ℝ) : halfCosInt (-t) = halfCosInt t := by
  unfold halfCosInt
  congr 1; ext v
  simp [mul_neg, neg_mul, Real.cos_neg]

theorem halfCosInt_pi_div_120 : halfCosInt (Real.pi / 120) = 1 / 2 := by
  unfold halfCosInt
  have h1 : ∀ v : ℝ, Real.cos (Real.pi * v) * Real.cos (120 * (Real.pi / 120) * v) =
      (1 + Real.cos (2 * Real.pi * v)) / 2 := by
    intro v
    have h120 : 120 * (Real.pi / 120) * v = Real.pi * v := by ring
    rw [h120, ← sq, Real.cos_sq]
    ring
  simp_rw [h1]
  have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun x => x / 2 + Real.sin (2 * Real.pi * x) / (4 * Real.pi))
        ((1 + Real.cos (2 * Real.pi * v)) / 2) v := by
    intro v _
    have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) v := by
      simpa using (hasDerivAt_id v).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => Real.sin (2 * Real.pi * x) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * v) * (2 * Real.pi) / (4 * Real.pi)) v := by
      have h := ((Real.hasDerivAt_sin (2 * Real.pi * v)).comp v
        ((hasDerivAt_id v).const_mul (2 * Real.pi))).div_const (4 * Real.pi)
      simpa [Function.comp_def, mul_one] using h
    convert hd1.add hd2 using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs1 : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]; exact Real.sin_pi
  have hs2 : Real.sin (2 * Real.pi * (-1 / 2)) = 0 := by
    rw [show 2 * Real.pi * (-1 / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]
  ring

theorem halfCosInt_ne {t : ℝ} (hpos : t ≠ Real.pi / 120) (hneg : t ≠ -(Real.pi / 120)) :
    halfCosInt t = 2 * Real.pi * Real.cos (120 * t / 2) / (Real.pi ^ 2 - (120 * t) ^ 2) := by
  unfold halfCosInt
  set a : ℝ := Real.pi + 120 * t
  set b : ℝ := Real.pi - 120 * t
  have ha : a ≠ 0 := by
    intro h; apply hneg; linarith
  have hb : b ≠ 0 := by
    intro h; apply hpos; linarith
  have hprod : ∀ v : ℝ, Real.cos (Real.pi * v) * Real.cos (120 * t * v) =
      (Real.cos (a * v) + Real.cos (b * v)) / 2 := by
    intro v
    have h1 : Real.pi * v + 120 * t * v = a * v := by simp [a]; ring
    have h2 : Real.pi * v - 120 * t * v = b * v := by simp [b]; ring
    have ha' := Real.cos_add (Real.pi * v) (120 * t * v)
    have hb' := Real.cos_sub (Real.pi * v) (120 * t * v)
    rw [h1] at ha'
    rw [h2] at hb'
    linarith
  simp_rw [hprod]
  have hderiv : ∀ v ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      HasDerivAt (fun x => Real.sin (a * x) / (2 * a) + Real.sin (b * x) / (2 * b))
        ((Real.cos (a * v) + Real.cos (b * v)) / 2) v := by
    intro v _
    have hd1 : HasDerivAt (fun x : ℝ => Real.sin (a * x) / (2 * a))
        (Real.cos (a * v) * a / (2 * a)) v := by
      have h := ((Real.hasDerivAt_sin (a * v)).comp v
        ((hasDerivAt_id v).const_mul a)).div_const (2 * a)
      simpa [Function.comp_def, mul_one] using h
    have hd2 : HasDerivAt (fun x : ℝ => Real.sin (b * x) / (2 * b))
        (Real.cos (b * v) * b / (2 * b)) v := by
      have h := ((Real.hasDerivAt_sin (b * v)).comp v
        ((hasDerivAt_id v).const_mul b)).div_const (2 * b)
      simpa [Function.comp_def, mul_one] using h
    convert hd1.add hd2 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsa : Real.sin (a * (1 / 2)) = Real.cos (120 * t / 2) := by
    rw [show a * (1 / 2) = 120 * t / 2 + Real.pi / 2 by simp [a]; ring]
    exact Real.sin_add_pi_div_two _
  have hsb : Real.sin (b * (1 / 2)) = Real.cos (120 * t / 2) := by
    rw [show b * (1 / 2) = Real.pi / 2 - 120 * t / 2 by simp [b]; ring]
    exact Real.sin_pi_div_two_sub _
  have hsa' : Real.sin (a * (-1 / 2)) = -Real.cos (120 * t / 2) := by
    rw [show a * (-1 / 2) = -(a * (1 / 2)) by ring, Real.sin_neg, hsa]
  have hsb' : Real.sin (b * (-1 / 2)) = -Real.cos (120 * t / 2) := by
    rw [show b * (-1 / 2) = -(b * (1 / 2)) by ring, Real.sin_neg, hsb]
  rw [hsa, hsb, hsa', hsb']
  have hab : Real.pi ^ 2 - (120 * t) ^ 2 = a * b := by simp [a, b]; ring
  rw [hab]
  field_simp
  simp [a, b]; ring

theorem kerFixed253_eq_halfCosInt_sq (t : ℝ) :
    kerFixed253 t = (120 / Real.pi) * (halfCosInt t) ^ 2 := by
  by_cases h : t = Real.pi / 120 ∨ t = -(Real.pi / 120)
  · rcases h with rfl | rfl
    · rw [kerFixed_pos253, halfCosInt_pi_div_120]; ring
    · rw [kerFixed_neg253, halfCosInt_even, halfCosInt_pi_div_120]; ring
  · push Not at h
    have hker : kerFixed253 t = ker253 t := by
      unfold kerFixed253; exact ite_eq_right (by tauto)
    rw [hker, halfCosInt_ne h.1 h.2]
    unfold ker253
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

theorem kerFixed253_continuous : Continuous kerFixed253 := by
  have : kerFixed253 = fun t => (120 / Real.pi) * (halfCosInt t) ^ 2 :=
    funext kerFixed253_eq_halfCosInt_sq
  rw [this]
  exact continuous_const.mul (halfCosInt_continuous.pow 2)

theorem kerFixed253_nonneg (t : ℝ) : 0 ≤ kerFixed253 t := by
  rw [kerFixed253_eq_halfCosInt_sq]
  positivity

theorem kerFixed253_even (t : ℝ) : kerFixed253 (-t) = kerFixed253 t := by
  rw [kerFixed253_eq_halfCosInt_sq, kerFixed253_eq_halfCosInt_sq, halfCosInt_even]

theorem kerFixed253_integrable : Integrable kerFixed253 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (kerFixed253_continuous.continuousOn (s := Set.Icc (-1 : ℝ) 1))
  set C : ℝ := max (2 * max M 0) (2 * (4 * Real.pi * 120 / 10000 ^ 2))
  have hdom : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' kerFixed253_continuous.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (kerFixed253_nonneg t)]
  by_cases ht : |t| ≤ 1
  · have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht
    have hbd : kerFixed253 t ≤ M := by
      have := hM t hmem
      rwa [Real.norm_of_nonneg (kerFixed253_nonneg t)] at this
    have ht2 : 1 + t ^ 2 ≤ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      linarith
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have hC1 : 2 * max M 0 ≤ C := le_max_left _ _
    have hM0 : M ≤ max M 0 := le_max_left _ _
    have hmax0 : 0 ≤ max M 0 := le_max_right _ _
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith
  · push Not at ht
    have ht1 : 1 ≤ t ^ 2 := by
      rcases lt_abs.mp ht with h | h <;> nlinarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos]
    have hne1 : t ≠ Real.pi / 120 := by
      intro h; subst h; rw [abs_of_pos (by positivity)] at ht; linarith
    have hne2 : t ≠ -(Real.pi / 120) := by
      intro h; subst h; rw [abs_neg, abs_of_pos (by positivity)] at ht; linarith
    have hker : kerFixed253 t = ker253 t := by
      unfold kerFixed253; exact ite_eq_right (by tauto)
    rw [hker]; unfold ker253
    have hden_ge : 10000 * t ^ 2 ≤ (120 * t) ^ 2 - Real.pi ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < 10000 * t ^ 2 := by positivity
    have hden_sq : (10000 * t ^ 2) ^ 2 ≤ (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 := by
      have : (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 = ((120 * t) ^ 2 - Real.pi ^ 2) ^ 2 := by ring
      rw [this]; nlinarith
    have hcos : Real.cos (120 * t / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    have hnum_nn : 0 ≤ 4 * Real.pi * 120 := by positivity
    have hstep1 : 4 * Real.pi * 120 * Real.cos (120 * t / 2) ^ 2 /
        (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 ≤
        4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 := by
      calc 4 * Real.pi * 120 * Real.cos (120 * t / 2) ^ 2 /
              (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2
          ≤ 4 * Real.pi * 120 * 1 / (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 := by
            gcongr
        _ = 4 * Real.pi * 120 / (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 := by ring
        _ ≤ 4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 := by
            gcongr
    have hC2 : 2 * (4 * Real.pi * 120 / 10000 ^ 2) ≤ C := le_max_right _ _
    have h1t : 1 + t ^ 2 ≤ 2 * t ^ 4 := by nlinarith
    have hstep2 : 4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 ≤ C * (1 + t ^ 2)⁻¹ := by
      have hpos1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      have hpos2 : (0 : ℝ) < t ^ 4 := by nlinarith
      rw [← div_eq_mul_inv, le_div_iff₀ hpos1]
      have heq : 4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 =
          (4 * Real.pi * 120 / 10000 ^ 2) / t ^ 4 := by ring
      rw [heq, div_mul_eq_mul_div, div_le_iff₀ hpos2]
      have hconst_nn : 0 ≤ 4 * Real.pi * 120 / 10000 ^ 2 := by positivity
      nlinarith
    exact le_trans hstep1 hstep2

/-- Self-convolution of phi253 equals win253 / 2 for u ∈ [0, 1]. -/
theorem phi253_conv_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ v : ℝ, phi253 v * phi253 (u - v) = win253 u / 2 := by
  have hsupp : ∀ v : ℝ, phi253 v * phi253 (u - v) =
      (Set.Ioc (u - 1 / 2) (1 / 2)).indicator
        (fun v => Real.cos (Real.pi * v) * Real.cos (Real.pi * (u - v))) v ∨
      v = u - 1 / 2 := by
    intro v
    by_cases hv : v = u - 1 / 2
    · exact Or.inr hv
    · left
      by_cases hmem : v ∈ Set.Ioc (u - 1 / 2) (1 / 2)
      · rw [Set.indicator_of_mem hmem]
        have h1 : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
        have h2 : |u - v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
        rw [phi253_eq_cos_of_le h1, phi253_eq_cos_of_le h2]
      · rw [Set.indicator_of_notMem hmem]
        have hnot : v < u - 1 / 2 ∨ 1 / 2 < v := by
          by_contra hc; push Not at hc
          apply hmem
          exact ⟨lt_of_le_of_ne hc.1 (Ne.symm hv), hc.2⟩
        rcases hnot with hlt | hgt
        · have : 1 / 2 < |u - v| := by
            rw [abs_of_pos (by linarith)]; linarith
          rw [phi253_eq_zero_of_gt this, mul_zero]
        · have : 1 / 2 < |v| := by
            rw [abs_of_pos (by linarith)]; linarith
          rw [phi253_eq_zero_of_gt this, zero_mul]
  have hae : (fun v : ℝ => phi253 v * phi253 (u - v)) =ᵐ[volume]
      (Set.Ioc (u - 1 / 2) (1 / 2)).indicator
        (fun v => Real.cos (Real.pi * v) * Real.cos (Real.pi * (u - v))) := by
    filter_upwards [show ∀ᵐ v : ℝ, v ≠ u - 1 / 2 from by simp [ae_iff]] with v hv
    exact (hsupp v).resolve_right hv
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : u - 1 / 2 ≤ 1 / 2)]
  have hprod : ∀ v : ℝ, Real.cos (Real.pi * v) * Real.cos (Real.pi * (u - v)) =
      (Real.cos (Real.pi * u) + Real.cos (Real.pi * (2 * v - u))) / 2 := by
    intro v
    have h1 : Real.pi * v + Real.pi * (u - v) = Real.pi * u := by ring
    have h2 : Real.pi * v - Real.pi * (u - v) = Real.pi * (2 * v - u) := by ring
    have ha := Real.cos_add (Real.pi * v) (Real.pi * (u - v))
    have hb := Real.cos_sub (Real.pi * v) (Real.pi * (u - v))
    rw [h1] at ha; rw [h2] at hb
    linarith
  simp_rw [hprod]
  have hderiv : ∀ v ∈ Set.uIcc (u - 1 / 2) (1 / 2),
      HasDerivAt (fun x => x * Real.cos (Real.pi * u) / 2 +
          Real.sin (Real.pi * (2 * x - u)) / (4 * Real.pi))
        ((Real.cos (Real.pi * u) + Real.cos (Real.pi * (2 * v - u))) / 2) v := by
    intro v _
    have hd1 : HasDerivAt (fun x : ℝ => x * Real.cos (Real.pi * u) / 2)
        (Real.cos (Real.pi * u) / 2) v := by
      simpa [one_mul] using ((hasDerivAt_id v).mul_const (Real.cos (Real.pi * u))).div_const (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * (2 * x - u)) / (4 * Real.pi))
        (Real.cos (Real.pi * (2 * v - u)) * (2 * Real.pi) / (4 * Real.pi)) v := by
      have hinner : HasDerivAt (fun x : ℝ => Real.pi * (2 * x - u)) (2 * Real.pi) v := by
        have h := (((hasDerivAt_id v).const_mul (2 : ℝ)).sub_const u).const_mul Real.pi
        simpa [mul_one, mul_comm] using h
      exact ((Real.hasDerivAt_sin (Real.pi * (2 * v - u))).comp v hinner).div_const (4 * Real.pi)
    convert hd1.add hd2 using 1
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hs1 : Real.sin (Real.pi * (2 * (1 / 2) - u)) = Real.sin (Real.pi * u) := by
    rw [show Real.pi * (2 * (1 / 2) - u) = Real.pi - Real.pi * u by ring]
    exact Real.sin_pi_sub _
  have hs2 : Real.sin (Real.pi * (2 * (u - 1 / 2) - u)) = -Real.sin (Real.pi * u) := by
    rw [show Real.pi * (2 * (u - 1 / 2) - u) = -(Real.pi - Real.pi * u) by ring,
      Real.sin_neg, Real.sin_pi_sub]
  rw [hs1, hs2]
  have habs : |u| = u := abs_of_nonneg hu0
  have hle : |u| ≤ 1 := by rwa [habs]
  unfold win253
  split_ifs
  rw [habs]
  ring

theorem phi253_conv_eq_win253 (u : ℝ) :
    ∫ v : ℝ, phi253 v * phi253 (u - v) = win253 u / 2 := by
  by_cases h1 : |u| ≤ 1
  · by_cases hu0 : 0 ≤ u
    · exact phi253_conv_nonneg hu0 ((abs_le.mp h1).2)
    · push Not at hu0
      have hneg : ∫ v : ℝ, phi253 v * phi253 (u - v) =
          ∫ v : ℝ, phi253 v * phi253 ((-u) - v) := by
        rw [← integral_neg_eq_self]
        congr 1; ext v
        rw [phi253_even, show u - (-v) = -((-u) - v) by ring, phi253_even]
      rw [hneg, phi253_conv_nonneg (by linarith) (by linarith [(abs_le.mp h1).1]), win253_even]
  · push Not at h1
    rw [win253_eq_zero_of_gt h1, zero_div]
    have hzero : ∀ v : ℝ, phi253 v * phi253 (u - v) = 0 := by
      intro v
      by_cases hv : |v| ≤ 1 / 2
      · have huv : 1 / 2 < |u - v| := by
          have htri : |u| ≤ |v| + |u - v| := by
            simpa [add_sub_cancel] using abs_add_le v (u - v)
          linarith
        rw [phi253_eq_zero_of_gt huv, mul_zero]
      · push Not at hv
        rw [phi253_eq_zero_of_gt hv, zero_mul]
    simp [hzero]

theorem halfCosInt_eq_complex_integral (t : ℝ) :
    (halfCosInt t : ℂ) = ∫ v : ℝ, (phi253 v : ℂ) * Complex.exp (↑(120 * t * v) * Complex.I) := by
  have hae : (fun v : ℝ => (phi253 v : ℂ) * Complex.exp (↑(120 * t * v) * Complex.I)) =ᵐ[volume]
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)).indicator
        (fun v => (Real.cos (Real.pi * v) : ℂ) * Complex.exp (↑(120 * t * v) * Complex.I)) := by
    filter_upwards [show ∀ᵐ v : ℝ, v ≠ -1 / 2 from by simp [ae_iff]] with v hv
    by_cases hmem : v ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem hmem]
      have habs : |v| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩
      rw [phi253_eq_cos_of_le habs]
    · rw [Set.indicator_of_notMem hmem]
      have hgt : 1 / 2 < |v| := by
        by_contra hc; push Not at hc
        apply hmem
        have hle := abs_le.mp hc
        exact ⟨lt_of_le_of_ne (by linarith [hle.1]) (Ne.symm hv), hle.2⟩
      rw [phi253_eq_zero_of_gt hgt]; simp
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hsplit : ∀ v : ℝ, (Real.cos (Real.pi * v) : ℂ) * Complex.exp (↑(120 * t * v) * Complex.I) =
      ((Real.cos (Real.pi * v) * Real.cos (120 * t * v) : ℝ) : ℂ) +
      ((Real.cos (Real.pi * v) * Real.sin (120 * t * v) : ℝ) : ℂ) * Complex.I := by
    intro v
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have him : (∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      ((Real.cos (Real.pi * v) * Real.sin (120 * t * v) : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    have hodd : ∫ v in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        Real.cos (Real.pi * v) * Real.sin (120 * t * v) = 0 := by
      have hsub := intervalIntegral.integral_comp_neg
        (f := fun v => Real.cos (Real.pi * v) * Real.sin (120 * t * v))
        (a := -1 / 2) (b := 1 / 2)
      have hneg : ∀ v : ℝ, Real.cos (Real.pi * -v) * Real.sin (120 * t * -v) =
          -(Real.cos (Real.pi * v) * Real.sin (120 * t * v)) := by
        intro v
        rw [mul_neg, mul_neg, Real.cos_neg, Real.sin_neg]; ring
      simp_rw [hneg] at hsub
      rw [intervalIntegral.integral_neg] at hsub
      have hbd : -(1 / 2 : ℝ) = -1 / 2 := by ring
      have hbd2 : -(-1 / 2 : ℝ) = 1 / 2 := by ring
      rw [hbd, hbd2] at hsub
      linarith
    rw [hodd]; simp
  rw [him, add_zero, intervalIntegral.integral_ofReal]
  rfl

theorem halfCosInt_sq_eq_win253_integral (t : ℝ) :
    ((halfCosInt t : ℂ) ^ 2) =
      (2 : ℂ)⁻¹ * ∫ u : ℝ, (win253 u : ℂ) * Complex.exp (↑(120 * t * u) * Complex.I) := by
  rw [sq, halfCosInt_eq_complex_integral]
  have h1 : (∫ v : ℝ, (phi253 v : ℂ) * Complex.exp (↑(120 * t * v) * Complex.I)) *
      (∫ w : ℝ, (phi253 w : ℂ) * Complex.exp (↑(120 * t * w) * Complex.I)) =
      ∫ v : ℝ, ∫ w : ℝ, (phi253 v : ℂ) * (phi253 w : ℂ) *
        Complex.exp (↑(120 * t * (v + w)) * Complex.I) := by
    rw [← integral_mul_const]
    congr 1; ext v
    rw [← integral_const_mul]
    congr 1; ext w
    rw [show (↑(120 * t * (v + w)) : ℂ) * Complex.I =
        ↑(120 * t * v) * Complex.I + ↑(120 * t * w) * Complex.I by push_cast; ring,
      Complex.exp_add]
    ring
  rw [h1]
  have hshift : ∀ v : ℝ, (∫ w : ℝ, (phi253 v : ℂ) * (phi253 w : ℂ) *
        Complex.exp (↑(120 * t * (v + w)) * Complex.I)) =
      ∫ u : ℝ, (phi253 v : ℂ) * (phi253 (u - v) : ℂ) *
        Complex.exp (↑(120 * t * u) * Complex.I) := by
    intro v
    rw [← integral_sub_right_eq_self _ v]
    congr 1; ext u
    simp [add_sub_cancel]
  simp_rw [hshift]
  have hint_prod : Integrable (Function.uncurry fun v u : ℝ =>
      (phi253 v : ℂ) * (phi253 (u - v) : ℂ) * Complex.exp (↑(120 * t * u) * Complex.I))
      (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((Complex.continuous_ofReal.comp (phi253_continuous.comp continuous_fst)).mul
        (Complex.continuous_ofReal.comp (phi253_continuous.comp (continuous_snd.sub continuous_fst)))).mul
        (by fun_prop)
    · apply HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).prod
          (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      intro ⟨v, u⟩ hne
      simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hne
      have hv : |v| ≤ 1 / 2 := by
        by_contra hc; push Not at hc
        apply hne; rw [phi253_eq_zero_of_gt hc]; simp
      have huv : |u - v| ≤ 1 / 2 := by
        by_contra hc; push Not at hc
        apply hne; rw [phi253_eq_zero_of_gt hc]; simp
      have hu : |u| ≤ 1 := by
        have htri : |u| ≤ |v| + |u - v| := by simpa [add_sub_cancel] using abs_add_le v (u - v)
        linarith
      exact ⟨abs_le.mp hv, abs_le.mp hu⟩
  rw [integral_integral_swap hint_prod]
  have hinner : ∀ u : ℝ, (∫ v : ℝ, (phi253 v : ℂ) * (phi253 (u - v) : ℂ) *
        Complex.exp (↑(120 * t * u) * Complex.I)) =
      (2 : ℂ)⁻¹ * ((win253 u : ℂ) * Complex.exp (↑(120 * t * u) * Complex.I)) := by
    intro u
    rw [integral_mul_const]
    have hreal : (∫ v : ℝ, (phi253 v : ℂ) * (phi253 (u - v) : ℂ)) =
        ((∫ v : ℝ, phi253 v * phi253 (u - v) : ℝ) : ℂ) := by
      have hfn : (fun v : ℝ => (phi253 v : ℂ) * (phi253 (u - v) : ℂ)) =
          fun v => Complex.ofRealCLM (phi253 v * phi253 (u - v)) := by
        ext v; simp
      rw [hfn]
      exact Complex.ofRealCLM.integral_comp_comm
        ((phi253_continuous.mul (phi253_continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact
            (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun v hv => by
            change phi253 v * phi253 (u - v) ≠ 0 at hv
            have hle : |v| ≤ 1 / 2 := by
              by_contra hc; push Not at hc
              apply hv; rw [phi253_eq_zero_of_gt hc, zero_mul]
            exact abs_le.mp hle))
    rw [hreal, phi253_conv_eq_win253]
    push_cast; ring
  simp_rw [hinner]
  rw [integral_const_mul]

theorem kerFixed253_invFourier_real (t : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ s : ℝ, (win253 (s / 120) : ℂ) * Complex.exp (↑(s * t) * Complex.I) =
      (kerFixed253 t : ℂ) := by
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s : ℝ => (win253 (s / 120) : ℂ) * Complex.exp (↑(s * t) * Complex.I)) (120 : ℝ)
  have h120 : |(120 : ℝ)⁻¹| = (120 : ℝ)⁻¹ := abs_of_pos (by norm_num)
  rw [h120, Complex.real_smul] at hscale
  have hsimp : (∫ u : ℝ, (win253 (120 * u / 120) : ℂ) *
        Complex.exp (↑(120 * u * t) * Complex.I)) =
      ∫ u : ℝ, (win253 u : ℂ) * Complex.exp (↑(120 * t * u) * Complex.I) := by
    congr 1; ext u
    rw [show (120 : ℝ) * u / 120 = u by ring, show (120 : ℝ) * u * t = 120 * t * u by ring]
  rw [hsimp] at hscale
  have hint_s : (∫ s : ℝ, (win253 (s / 120) : ℂ) * Complex.exp (↑(s * t) * Complex.I)) =
      (120 : ℂ) * ∫ u : ℝ, (win253 u : ℂ) * Complex.exp (↑(120 * t * u) * Complex.I) := by
    rw [hscale]
    push_cast; ring
  have hconst : ((120 / Real.pi : ℝ) : ℂ) * (2 : ℂ)⁻¹ = (2 * (Real.pi : ℂ))⁻¹ * (120 : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.ofReal_div]
    norm_num
    field_simp
  rw [hint_s, kerFixed253_eq_halfCosInt_sq, Complex.ofReal_mul, Complex.ofReal_pow,
    halfCosInt_sq_eq_win253_integral, ← mul_assoc, ← hconst, mul_assoc]

theorem kerFixed253_invFourier_Icc (t : ℝ) :
    (2 * (Real.pi : ℂ))⁻¹ *
      ∫ s in Set.Icc (-120 : ℝ) 120, (win253 (s / 120) : ℂ) * Complex.exp (↑(s * t) * Complex.I) =
      (kerFixed253 t : ℂ) := by
  rw [← kerFixed253_invFourier_real t]
  congr 1
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext s
  by_cases hs : s ∈ Set.Icc (-120 : ℝ) 120
  · simp [Set.indicator, hs]
  · rw [Set.indicator_of_notMem hs]
    have hgt : 1 < |s / 120| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      have h120 : 120 < |s| := by
        by_contra hc; push Not at hc
        exact hs (abs_le.mp hc)
      linarith
    rw [win253_eq_zero_of_gt hgt]; simp

/-- Rescaled window for unit-frequency Fourier transform. -/
def winFreq253 (ξ : ℝ) : ℂ :=
  (win253 (2 * Real.pi * ξ / 120) : ℂ)

theorem winFreq253_continuous : Continuous winFreq253 := by
  unfold winFreq253
  exact Complex.continuous_ofReal.comp (win253_continuous.comp (by fun_prop))

theorem winFreq253_integrable : Integrable winFreq253 := by
  apply winFreq253_continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(60 / Real.pi)) (b := 60 / Real.pi))
  intro ξ hξ
  simp only [Function.mem_support, winFreq253, ne_eq, Complex.ofReal_eq_zero] at hξ
  have hle : |2 * Real.pi * ξ / 120| ≤ 1 := by
    by_contra hc; push Not at hc
    exact hξ (win253_eq_zero_of_gt hc)
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |ξ| ≤ 60 / Real.pi := by
    have h1 : |2 * Real.pi * ξ / 120| = Real.pi / 60 * |ξ| := by
      rw [show 2 * Real.pi * ξ / 120 = (Real.pi / 60) * ξ by ring,
        abs_mul, abs_of_pos (by positivity)]
    rw [h1] at hle
    rw [le_div_iff₀ hpi]
    linarith
  exact abs_le.mp habs

theorem fourierInv_winFreq253 (t : ℝ) : 𝓕⁻ winFreq253 t = (kerFixed253 t : ℂ) := by
  have hdef : 𝓕⁻ winFreq253 t =
      ∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) * winFreq253 ξ := by
    simp only [FourierTransformInv.fourierInv, VectorFourier.fourierIntegral,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, LinearMap.neg_apply, neg_neg,
      innerₗ, innerₛₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    congr 1; ext ξ
    congr 2; push_cast; ring
  rw [hdef]
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s : ℝ => (win253 (s / 120) : ℂ) * Complex.exp (↑(s * t) * Complex.I))
    (2 * Real.pi)
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), Complex.real_smul] at hscale
  have hlhs : (∫ ξ : ℝ, Complex.exp (↑(2 * Real.pi * (ξ * t)) * Complex.I) * winFreq253 ξ) =
      ∫ ξ : ℝ, (win253 (2 * Real.pi * ξ / 120) : ℂ) *
        Complex.exp (↑(2 * Real.pi * ξ * t) * Complex.I) := by
    congr 1; ext ξ
    unfold winFreq253
    rw [mul_comm, show 2 * Real.pi * (ξ * t) = 2 * Real.pi * ξ * t by ring]
  rw [hlhs, hscale]
  rw [← kerFixed253_invFourier_real t]
  push_cast; rfl

theorem fourier_winFreq253 (t : ℝ) : 𝓕 winFreq253 t = (kerFixed253 t : ℂ) := by
  have hdef : 𝓕 winFreq253 t = 𝓕⁻ winFreq253 (-t) := by
    simp only [FourierTransform.fourier, FourierTransformInv.fourierInv,
      VectorFourier.fourierIntegral, LinearMap.neg_apply, neg_neg]
    congr 1; ext ξ
    change 𝐞 (-(inner ℝ ξ t)) • winFreq253 ξ = 𝐞 (inner ℝ ξ (-t)) • winFreq253 ξ
    rw [inner_neg_right]
  rw [hdef, fourierInv_winFreq253, kerFixed253_even]

theorem kerFixed253_fourier (g : ℝ) :
    (∫ t : ℝ, (kerFixed253 t : ℂ) * Complex.exp (↑(g * (-t)) * Complex.I)) =
      (win253 (g / 120) : ℂ) := by
  have h'f : Integrable (𝓕 winFreq253) := by
    have : 𝓕 winFreq253 = fun t => (kerFixed253 t : ℂ) := funext fourier_winFreq253
    rw [this]
    exact kerFixed253_integrable.ofReal
  have hinv := congrFun (winFreq253_continuous.fourier_fourierInv_eq winFreq253_integrable h'f)
    (g / (2 * Real.pi))
  have hlhs : 𝓕 (𝓕⁻ winFreq253) (g / (2 * Real.pi)) =
      ∫ t : ℝ, (kerFixed253 t : ℂ) * Complex.exp (↑(g * (-t)) * Complex.I) := by
    simp only [FourierTransform.fourier, VectorFourier.fourierIntegral,
      Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 1; ext t
    rw [fourierInv_winFreq253, mul_comm]
    congr 2
    change (↑(2 * Real.pi * -(inner ℝ t (g / (2 * Real.pi)))) : ℂ) * Complex.I = ↑(g * (-t)) * Complex.I
    simp only [RCLike.inner_apply, conj_trivial]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 * Real.pi * -(g / (2 * Real.pi) * t) = g * (-t) := by field_simp
    rw [heq]
  have hrhs : winFreq253 (g / (2 * Real.pi)) = (win253 (g / 120) : ℂ) := by
    unfold winFreq253
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    rw [show 2 * Real.pi * (g / (2 * Real.pi)) / 120 = g / 120 by field_simp]
  rw [hlhs, hrhs] at hinv
  exact hinv

#print axioms kerFixed253_integrable
#print axioms kerFixed253_invFourier_Icc
#print axioms kerFixed253_fourier

end
