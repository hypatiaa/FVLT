import NeonL1
import Reduction253

open MeasureTheory Filter Topology Real Complex

noncomputable section

/-! ## Part 1: Kernel Normalization and Nonnegativity (kerFixed253 and ker253) -/

theorem kerFixed253_integral_eq_one : (∫ t : ℝ, kerFixed253 t) = 1 := by
  have h0 := kerFixed253_fourier 0
  have hlhs : (∫ t : ℝ, (kerFixed253 t : ℂ) * Complex.exp (↑((0 : ℝ) * (-t)) * Complex.I)) =
      ((∫ t : ℝ, kerFixed253 t : ℝ) : ℂ) := by
    have hsimp : (fun t : ℝ => (kerFixed253 t : ℂ) * Complex.exp (↑((0 : ℝ) * (-t)) * Complex.I)) =
        fun t : ℝ => Complex.ofRealCLM (kerFixed253 t) := by
      ext t; simp
    rw [hsimp]
    exact Complex.ofRealCLM.integral_comp_comm kerFixed253_integrable
  have hrhs : (win253 ((0 : ℝ) / 120) : ℂ) = (1 : ℂ) := by
    simp [win253]
  rw [hlhs, hrhs] at h0
  exact Complex.ofReal_injective h0

theorem ker253_ae_eq_kerFixed253 : ker253 =ᵐ[volume] kerFixed253 := by
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ Real.pi / 120 from by simp [ae_iff],
    show ∀ᵐ t : ℝ, t ≠ -(Real.pi / 120) from by simp [ae_iff]] with t h1 h2
  unfold kerFixed253
  exact (ite_eq_right (by rintro (e | e); exact h1 e; exact h2 e)).symm

theorem ker253_integrable : Integrable ker253 :=
  kerFixed253_integrable.congr ker253_ae_eq_kerFixed253.symm

theorem ker253_integral_eq_one : (∫ t : ℝ, ker253 t) = 1 := by
  rw [integral_congr_ae ker253_ae_eq_kerFixed253]
  exact kerFixed253_integral_eq_one

theorem ker253_nonneg (t : ℝ) : 0 ≤ ker253 t := by
  unfold ker253
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem kerFixed253_shift_integrable (Y : ℝ) : Integrable (fun u : ℝ => kerFixed253 (Y - u)) :=
  kerFixed253_integrable.comp_sub_left Y

theorem ker253_shift_integrable (Y : ℝ) : Integrable (fun u : ℝ => ker253 (Y - u)) :=
  ker253_integrable.comp_sub_left Y

theorem kerFixed253_shift_integral_eq_one (Y : ℝ) : (∫ u : ℝ, kerFixed253 (Y - u)) = 1 := by
  rw [integral_sub_left_eq_self kerFixed253 volume Y]
  exact kerFixed253_integral_eq_one

theorem ker253_shift_integral_eq_one (Y : ℝ) : (∫ u : ℝ, ker253 (Y - u)) = 1 := by
  rw [integral_sub_left_eq_self ker253 volume Y]
  exact ker253_integral_eq_one

/-! ## Part 2: Explicit O((Y - U0)^(-3)) Left-Tail Bound and hTail Vanishing -/

def tailConst253 : ℝ := 4 * Real.pi * 120 / (3 * 10000 ^ 2)

theorem tailConst253_pos : 0 < tailConst253 := by
  unfold tailConst253
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem kerFixed253_tail_pointwise {t : ℝ} (ht : 1 ≤ t) :
    kerFixed253 t ≤ (4 * Real.pi * 120 / 10000 ^ 2) * t ^ (-4 : ℝ) := by
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have ht_pos : 0 < t := by linarith
  have hne1 : t ≠ Real.pi / 120 := by linarith
  have hne2 : t ≠ -(Real.pi / 120) := by linarith
  have hker : kerFixed253 t = ker253 t := by
    unfold kerFixed253
    exact ite_eq_right (by rintro (e | e); exact hne1 e; exact hne2 e)
  rw [hker]
  unfold ker253
  have hcos : Real.cos (120 * t / 2) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hnum : 4 * Real.pi * 120 * Real.cos (120 * t / 2) ^ 2 ≤ 4 * Real.pi * 120 := by
    have h4 : 0 ≤ 4 * Real.pi * 120 := by positivity
    nlinarith
  have hden_ge : 10000 * t ^ 2 ≤ (120 * t) ^ 2 - Real.pi ^ 2 := by
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  have hden_pos : 0 < 10000 * t ^ 2 := by positivity
  have hsq_eq : (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 = ((120 * t) ^ 2 - Real.pi ^ 2) ^ 2 := by ring
  have hden_sq : (10000 * t ^ 2) ^ 2 ≤ (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 := by
    rw [hsq_eq]
    exact pow_le_pow_left₀ hden_pos.le hden_ge 2
  have hstep1 : 4 * Real.pi * 120 * Real.cos (120 * t / 2) ^ 2 / (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 ≤
      4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 := by
    calc 4 * Real.pi * 120 * Real.cos (120 * t / 2) ^ 2 / (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2
        ≤ 4 * Real.pi * 120 / (Real.pi ^ 2 - (120 * t) ^ 2) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ 4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
  have hrpow : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht_pos.le, Real.rpow_natCast]
  have hsimp : 4 * Real.pi * 120 / (10000 * t ^ 2) ^ 2 =
      (4 * Real.pi * 120 / 10000 ^ 2) * t ^ (-4 : ℝ) := by
    rw [hrpow]
    field_simp
  linarith

theorem kerFixed253_Ioi_tail_bound {R : ℝ} (hR : 1 ≤ R) :
    ∫ t in Set.Ioi R, kerFixed253 t ≤ tailConst253 / R ^ 3 := by
  have hR_pos : 0 < R := by linarith
  have hint_pow : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Set.Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR_pos
  have hmono : ∫ t in Set.Ioi R, kerFixed253 t ≤
      ∫ t in Set.Ioi R, (4 * Real.pi * 120 / 10000 ^ 2) * t ^ (-4 : ℝ) := by
    apply setIntegral_mono_on kerFixed253_integrable.integrableOn
      (hint_pow.const_mul _) measurableSet_Ioi
    intro t ht
    exact kerFixed253_tail_pointwise (le_trans hR (le_of_lt ht))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hR_pos] at hmono
  have hrpow3 : -R ^ ((-4 : ℝ) + 1) / ((-4 : ℝ) + 1) = (3 * R ^ 3)⁻¹ := by
    have h3 : (-4 : ℝ) + 1 = -((3 : ℕ) : ℝ) := by norm_num
    rw [h3, Real.rpow_neg hR_pos.le, Real.rpow_natCast]
    push_cast
    field_simp
  rw [hrpow3] at hmono
  have hceq : (4 * Real.pi * 120 / 10000 ^ 2) * (3 * R ^ 3)⁻¹ = tailConst253 / R ^ 3 := by
    unfold tailConst253
    field_simp
  linarith

theorem kerFixed253_left_tail_eq_Ioi (Y U0 : ℝ) :
    (∫ u : ℝ, (if u < U0 then kerFixed253 (Y - u) else 0)) =
      ∫ t in Set.Ioi (Y - U0), kerFixed253 t := by
  have h1 : (fun u : ℝ => if u < U0 then kerFixed253 (Y - u) else 0) =
      fun u : ℝ => (Set.Ioi (Y - U0)).indicator kerFixed253 (Y - u) := by
    ext u
    by_cases hu : u < U0
    · have hgt : Y - U0 < Y - u := by linarith
      simp [hu, hgt]
    · have hle : ¬ (Y - U0 < Y - u) := by linarith
      simp [hu, hle]
  rw [h1, integral_sub_left_eq_self ((Set.Ioi (Y - U0)).indicator kerFixed253) volume Y,
    integral_indicator measurableSet_Ioi]

theorem kerFixed253_left_tail_integrable (Y U0 : ℝ) :
    Integrable (fun u : ℝ => if u < U0 then kerFixed253 (Y - u) else 0) := by
  have h1 : (fun u : ℝ => if u < U0 then kerFixed253 (Y - u) else 0) =
      (Set.Iio U0).indicator (fun u : ℝ => kerFixed253 (Y - u)) := by
    ext u; by_cases hu : u < U0 <;> simp [Set.indicator, hu]
  rw [h1]
  exact (kerFixed253_shift_integrable Y).indicator measurableSet_Iio

theorem ker253_left_tail_integrable (Y U0 : ℝ) :
    Integrable (fun u : ℝ => if u < U0 then ker253 (Y - u) else 0) := by
  have h1 : (fun u : ℝ => if u < U0 then ker253 (Y - u) else 0) =
      (Set.Iio U0).indicator (fun u : ℝ => ker253 (Y - u)) := by
    ext u; by_cases hu : u < U0 <;> simp [Set.indicator, hu]
  rw [h1]
  exact (ker253_shift_integrable Y).indicator measurableSet_Iio

theorem kerFixed253_left_tail_explicit {Y U0 : ℝ} (h : 1 ≤ Y - U0) :
    ∫ u : ℝ, (if u < U0 then kerFixed253 (Y - u) else 0) ≤ tailConst253 / (Y - U0) ^ 3 := by
  rw [kerFixed253_left_tail_eq_Ioi]
  exact kerFixed253_Ioi_tail_bound h

theorem ker253_left_tail_explicit {Y U0 : ℝ} (h : 1 ≤ Y - U0) :
    ∫ u : ℝ, (if u < U0 then ker253 (Y - u) else 0) ≤ tailConst253 / (Y - U0) ^ 3 := by
  have hae : (fun u : ℝ => if u < U0 then ker253 (Y - u) else 0) =ᵐ[volume]
      fun u : ℝ => if u < U0 then kerFixed253 (Y - u) else 0 := by
    filter_upwards [kerFixed_ae253 Y] with u hu
    by_cases hlt : u < U0 <;> simp [hlt, hu]
  rw [integral_congr_ae hae]
  exact kerFixed253_left_tail_explicit h

/-- Matches Mod9Energy.eventual_exceedance_of_ingham `hTail` hypothesis for kerFixed253. -/
theorem kerFixed253_left_tail_vanish (U0 : ℝ) :
    ∀ η > 0, ∃ Y2 : ℝ, ∀ Y ≥ Y2,
      ∫ u : ℝ, (if u < U0 then kerFixed253 (Y - u) else 0) ≤ η := by
  intro η hη
  refine ⟨U0 + max 1 (tailConst253 / η), fun Y hY => ?_⟩
  have h1 : 1 ≤ Y - U0 := by linarith [le_max_left (1 : ℝ) (tailConst253 / η)]
  have h2 : tailConst253 / η ≤ Y - U0 := by linarith [le_max_right (1 : ℝ) (tailConst253 / η)]
  have hle := kerFixed253_left_tail_explicit h1
  have hsq : 1 ≤ (Y - U0) ^ 2 := by nlinarith
  have hpow : Y - U0 ≤ (Y - U0) ^ 3 := by nlinarith
  have hdiv : tailConst253 / (Y - U0) ^ 3 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hc : tailConst253 ≤ (Y - U0) * η := (div_le_iff₀ hη).mp h2
    nlinarith
  linarith

/-- Matches Mod9Energy.eventual_exceedance_of_ingham `hTail` hypothesis for ker253. -/
theorem ker253_left_tail_vanish (U0 : ℝ) :
    ∀ η > 0, ∃ Y2 : ℝ, ∀ Y ≥ Y2,
      ∫ u : ℝ, (if u < U0 then ker253 (Y - u) else 0) ≤ η := by
  intro η hη
  obtain ⟨Y2, hY2⟩ := kerFixed253_left_tail_vanish U0 η hη
  refine ⟨Y2, fun Y hY => ?_⟩
  have hae : (fun u : ℝ => if u < U0 then ker253 (Y - u) else 0) =ᵐ[volume]
      fun u : ℝ => if u < U0 then kerFixed253 (Y - u) else 0 := by
    filter_upwards [kerFixed_ae253 Y] with u hu
    by_cases hlt : u < U0 <;> simp [hlt, hu]
  rw [integral_congr_ae hae]
  exact hY2 Y hY

/-! ## Part 3: Audit of L1/L2 Hypotheses Against Reduction253.lean -/

theorem mica_inv253 : inv253 := by
  intro y
  unfold invTwoPi253 seg253 wt253 osc253
  rw [← kerFixed253_invFourier_Icc y]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [mul_comm, show y * t = t * y by ring]

theorem mica_mode253 (g : ℝ) : (∫ t : ℝ, mode253 g t) = (win253 (g / 120) : ℂ) :=
  kerFixed253_fourier g

/-- Independent L1/L2 audit theorem: verifies MicaL1 discharges ALL remaining hypotheses
    of Reduction253.analyticReduction253 (zero L2 gaps) and closes the cubicIngham statement. -/
theorem mica_audit_cubicIngham (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (inside : ∀ k, |γ k| < 120)
    (H : ℂ → ℂ) (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1/4 ∧ |z.im| ≤ 120})
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ) * Complex.I)) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |Real.sqrt 2 * (conv253 Y).re - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |Real.sqrt 2 * (conv253 Y).im - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ :=
  fromComplex253 _ _ (analyticReduction253 r γ bounded inside H hc poles
    kerFixed253_integrable mica_inv253 (fun g _ => mica_mode253 g))

#print axioms kerFixed253_integral_eq_one
#print axioms ker253_integral_eq_one
#print axioms kerFixed253_left_tail_explicit
#print axioms kerFixed253_left_tail_vanish
#print axioms ker253_left_tail_vanish
#print axioms mica_inv253
#print axioms mica_mode253
#print axioms mica_audit_cubicIngham

end
