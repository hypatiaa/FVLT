import FirstPhasePanel
import Zeta.EulerMaclaurin.ErrorBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.CauchyIntegral

/-! An unconditional Euler–Maclaurin bound on the first panel's larger Taylor circle. -/

open scoped BigOperators Nat Real NNReal ENNReal
open Metric Set Complex

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel

private def emCutoff : ℕ := 256^5

private theorem cutoff_one : (1 : ℝ) ≤ emCutoff := by norm_num [emCutoff]

private theorem cutoff_rpow (r : ℝ) : (emCutoff : ℝ) ^ r = (256 : ℝ) ^ (5 * r) := by
  rw [show (emCutoff : ℝ) = (256 : ℝ) ^ (5 : ℕ) by norm_num [emCutoff],
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 256) 5 r]
  rfl

private theorem cutoff_positive_power : (emCutoff : ℝ) ^ (4 / 5 : ℝ) = 256^4 := by
  rw [cutoff_rpow, show 5 * (4 / 5 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

private theorem cutoff_negative_power : (emCutoff : ℝ) ^ (-6 / 5 : ℝ) = (256^6 : ℝ)⁻¹ := by
  rw [cutoff_rpow, show 5 * (-6 / 5 : ℝ) = -(6 : ℝ) by norm_num,
    Real.rpow_neg (by norm_num), show (6 : ℝ) = (6 : ℕ) by norm_num, Real.rpow_natCast]

private theorem sum_small_power :
    (∑ n ∈ Finset.Ico 1 emCutoff, (n : ℝ) ^ (-1 / 5 : ℝ)) ≤ (12 * 10^9 : ℝ) := by
  let f : ℝ → ℝ := fun x => x ^ (-1 / 5 : ℝ)
  have ha : AntitoneOn f (Icc (1 : ℝ) emCutoff) := by
    apply (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-1 / 5 : ℝ) ≤ 0)).mono
    intro x hx
    exact (by norm_num : (0 : ℝ) < 1).trans_le hx.1
  have hInt : (∫ x in (1 : ℝ)..(emCutoff : ℝ), f x) ≤ (6 * 10^9 : ℝ) := by
    dsimp [f]
    rw [integral_rpow (Or.inl (by norm_num)), show (-1 / 5 : ℝ) + 1 = 4 / 5 by norm_num,
      cutoff_positive_power, Real.one_rpow]
    norm_num
  have ht : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 5 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 2 ^ (-1 : ℤ) by norm_num, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  calc
    _ ≤ ∑ n ∈ Finset.Ico 1 emCutoff, 2 * f (↑(n + 1) : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have h : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have hnn : (0 : ℝ) < n := by linarith
      have hr : (n : ℝ) + 1 ≤ 2 * n := by linarith
      have hv := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < n + 1) hr
        (by norm_num : (-1 / 5 : ℝ) ≤ 0)
      rw [Real.mul_rpow (by norm_num) hnn.le] at hv
      have hw := mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg hnn.le (-1 / 5 : ℝ))
      simp only [f, Nat.cast_add, Nat.cast_one]
      linarith
    _ = 2 * (∑ n ∈ Finset.Ico 1 emCutoff, f (↑(n + 1) : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * (∫ x in (1 : ℝ)..(emCutoff : ℝ), f x) := by
      have ha' : AntitoneOn f (Icc ((1 : ℕ) : ℝ) (emCutoff : ℝ)) := by simpa using ha
      have hsum := AntitoneOn.sum_le_integral_Ico (a := 1) (b := emCutoff)
        (by norm_num [emCutoff]) ha'
      exact mul_le_mul_of_nonneg_left (by simpa using hsum) (by norm_num)
    _ ≤ _ := by linarith

private theorem circle_coordinates {s : ℂ} (hs : s ∈ closedBall center (18 / 25 : ℝ)) :
    (1 / 5 : ℝ) ≤ s.re ∧ (10^12 : ℝ) ≤ s.im ∧ ‖s‖ ≤ (3500000000000 : ℝ) := by
  have hb : ‖s - center‖ ≤ (18 / 25 : ℝ) := by simpa [mem_closedBall, dist_eq_norm] using hs
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hb)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hb)
  have hc : ‖center‖ ≤ (3400000000000 : ℝ) := by
    apply (norm_le_abs_re_add_abs_im _).trans
    norm_num [center, height]
  have hn := (norm_sub_norm_le s center).trans hb
  norm_num [center, height, Complex.sub_re, Complex.sub_im] at hr hi
  exact ⟨by linarith [hr.1], by linarith [hi.1], by linarith⟩

private theorem zeta_on_circle {s : ℂ} (hs : s ∈ closedBall center (18 / 25 : ℝ)) :
    ‖riemannZeta s‖ ≤ (25 * 10^9 : ℝ) := by
  obtain ⟨hr, hi, hn⟩ := circle_coordinates hs
  have hN : 1 ≤ emCutoff := by norm_num [emCutoff]
  have hσ : -(2 * (0 : ℕ) + 1 : ℝ) < s.re := by norm_num; linarith
  have hsep : (10^12 : ℝ) ≤ ‖s - 1‖ := by
    have h : s.im ≤ ‖s - 1‖ := by
      simpa only [Complex.sub_im, Complex.one_im, sub_zero, abs_of_nonneg (by linarith : 0 ≤ s.im)]
        using Complex.abs_im_le_norm (s - 1)
    exact hi.trans h
  have hs1 : s ≠ 1 := by intro hs1; norm_num [hs1] at hsep
  have hprefix : ‖∑ n ∈ Finset.Ico 1 emCutoff, (n : ℂ) ^ (-s)‖ ≤ (12 * 10^9 : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans sum_small_power)
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have htail : ‖(emCutoff : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one (by positivity : 0 < ‖s-1‖), ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < emCutoff), Complex.sub_re,
      Complex.one_re]
    calc
      _ ≤ (emCutoff : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le cutoff_one (by linarith)
      _ ≤ (10^12 : ℝ) := by rw [cutoff_positive_power]; norm_num
      _ ≤ _ := hsep
  have hhalf : ‖(emCutoff : ℂ) ^ (-s) / 2‖ ≤ 1 := by
    rw [norm_div, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < emCutoff), Complex.neg_re]
    have h := Real.rpow_le_one_of_one_le_of_nonpos cutoff_one (by linarith : -s.re ≤ 0)
    norm_num
    linarith
  have hR : ‖zetaRemainder s 0 emCutoff‖ ≤ (5 * 10^9 : ℝ) := by
    have hplus : ‖s + 1‖ ≤ (4 * 10^12 : ℝ) :=
      (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hp : ‖(emCutoff : ℂ) ^ (-s - 1)‖ ≤ (256^6 : ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
        (by positivity : (0 : ℝ) < emCutoff), Complex.sub_re, Complex.neg_re, Complex.one_re, ← cutoff_negative_power]
      exact Real.rpow_le_rpow_of_exponent_le cutoff_one (by linarith)
    refine (norm_zetaRemainder_le s 0 emCutoff hN hσ).trans ?_
    norm_num [zetaRemainderBound, bernoulli_two, ascPochhammer_one, Polynomial.eval_X, norm_mul]
    calc
      _ ≤ ((4 * 10^12 : ℝ) / 1) * (12⁻¹ * (4 * 10^12) * (256^6)⁻¹) := by
        gcongr <;> linarith
      _ ≤ _ := by norm_num
  rw [riemannZeta_eq_approximant_add_remainder s 0 emCutoff hN hσ hs1]
  have hA : ‖zetaApproximant s 0 emCutoff‖ ≤ (12 * 10^9 + 2 : ℝ) := by
    simp only [zetaApproximant, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty, add_zero]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hprefix htail)) hhalf).trans_eq (by ring))
  exact (norm_add_le _ _).trans ((add_le_add hA hR).trans (by norm_num))

/-- Certified bound on the radius-0.72 disk used for the first panel's Cauchy estimate. -/
theorem principalThree_firstPanel_outer_norm {s : ℂ} (hs : s ∈ closedBall center (18 / 25 : ℝ)) :
    ‖principalThree s‖ ≤ (50000000000 : ℝ) := by
  have hpow : ‖(3 : ℂ)^(-s)‖ ≤ 1 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [(circle_coordinates hs).1])
  have hf : ‖1 - (3 : ℂ)^(-s)‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) ((3 : ℂ)^(-s))
    rw [norm_one] at h
    linarith
  rw [principalThree, norm_mul]
  exact (mul_le_mul hf (zeta_on_circle hs) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

#print axioms principalThree_firstPanel_outer_norm

private theorem principal_differentiable_on_outer :
    DifferentiableOn ℂ principalThree (closedBall center (18 / 25 : ℝ)) := by
  intro s hs
  have hs1 : s ≠ 1 := by
    have hh := (circle_coordinates hs).2.1
    intro he
    norm_num [he] at hh
  unfold principalThree
  exact (((differentiableAt_const (1 : ℂ)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0)))).mul
    (differentiableAt_riemannZeta hs1)).differentiableWithinAt

/-- The actual Taylor coefficients on the sample circle, scaled to its unit coordinate. -/
def panelCauchyCoeff (n : ℕ) : ℂ :=
  cauchyPowerSeries principalThree center (18 / 25 : ℝ) n (fun _ => (27 / 100 : ℂ))

theorem panelCauchyCoeff_bound (n : ℕ) : ‖panelCauchyCoeff n‖ ≤ (50000000000 : ℝ) * q ^ n := by
  let g : ℝ → ℝ := fun θ => ‖principalThree (circleMap center (18/25 : ℝ) θ)‖
  have hmem (θ : ℝ) := circleMap_mem_closedBall center (by norm_num : (0 : ℝ) ≤ 18 / 25) θ
  have hcont : Continuous g :=
    (principal_differentiable_on_outer.continuousOn.comp_continuous
      (by fun_prop : Continuous (circleMap center (18 / 25 : ℝ))) hmem).norm
  have hInt : (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) ≤ (2 * Real.pi) * 50000000000 := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (hcont.intervalIntegrable (0 : ℝ) (2 * Real.pi))
      (intervalIntegrable_const (c := (50000000000 : ℝ)))
      (fun θ _ => principalThree_firstPanel_outer_norm (hmem θ))
    simpa [mul_comm] using h
  have hinv : (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, g θ) ≤ 50000000000 := by
    exact (mul_le_mul_of_nonneg_left hInt (by positivity)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hC := norm_cauchyPowerSeries_le principalThree center (18 / 25 : ℝ) n
  change ‖cauchyPowerSeries principalThree center (18 / 25 : ℝ) n‖ ≤
    ((2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..2 * Real.pi, g θ)) * |18 / 25|⁻¹ ^ n at hC
  have hC' : ‖cauchyPowerSeries principalThree center (18 / 25 : ℝ) n‖ ≤
      (50000000000 : ℝ) * (25 / 18) ^ n := by
    exact hC.trans (by norm_num at *; gcongr)
  have hR : ‖(27 / 100 : ℂ)‖ = (27 / 100 : ℝ) := by norm_num [norm_div]
  calc
    ‖panelCauchyCoeff n‖ ≤ ‖cauchyPowerSeries principalThree center (18 / 25 : ℝ) n‖ *
        (27 / 100 : ℝ) ^ n := by
      simpa only [panelCauchyCoeff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hR] using
        (cauchyPowerSeries principalThree center (18 / 25 : ℝ) n).le_opNorm (fun _ => (27 / 100 : ℂ))
    _ ≤ ((50000000000 : ℝ) * (25 / 18) ^ n) * (27 / 100) ^ n := by gcongr
    _ = (50000000000 : ℝ) * q ^ n := by rw [mul_assoc, ← mul_pow]; norm_num [q]

theorem panelCauchyCoeff_series {s : ℂ} (hs : ‖s - center‖ ≤ (27 / 100 : ℝ)) :
    principalThree s = ∑' n : ℕ, panelCauchyCoeff n * scaled s ^ n := by
  let R : ℝ≥0 := ⟨18/25, by norm_num⟩
  have hR : 0 < R := by change (0 : ℝ) < 18 / 25; norm_num
  have hp := principal_differentiable_on_outer.hasFPowerSeriesOnBall (R := R) hR
  have hball : s ∈ Metric.eball center (R : ENNReal) := by
    rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe]
    have hd : dist s center < (R : ℝ) := by rw [dist_eq_norm]; exact hs.trans_lt (by norm_num : (27 / 100 : ℝ) < 18 / 25)
    exact_mod_cast hd
  have hseries := (hp.hasSum_sub hball).tsum_eq
  rw [← hseries]
  apply tsum_congr
  intro n
  have hh : s - center = (27 / 100 : ℂ) * scaled s := by
    unfold scaled
    push_cast
    ring
  change cauchyPowerSeries principalThree center (18 / 25 : ℝ) n (fun _ => s - center) = _
  simp only [panelCauchyCoeff, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hh, mul_pow]
  ring

/-- The first-panel bound now requires only the folded coefficient boxes. -/
theorem firstPanel_reciprocal_of_coefficient_boxes {s : ℂ} (hs : inPanel s)
    (h : coefficientBoxes panelCauchyCoeff) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) := by
  apply firstPanel_reciprocal_of_replayed_inputs hs ?_ panelCauchyCoeff_bound h
  apply panelCauchyCoeff_series
  have hh := scaled_norm_le hs
  rw [scaled, norm_mul] at hh
  have hc : ‖((100 / 27 : ℝ) : ℂ)‖ = 100 / 27 := by simp
  rw [hc] at hh
  linarith

#print axioms panelCauchyCoeff_bound
#print axioms panelCauchyCoeff_series
#print axioms firstPanel_reciprocal_of_coefficient_boxes

end FVLT.PhaseAwarePanels.FirstPanel
