import NextPanelReferenceCenters
import Zeta.Gamma.LogGammaEM

/-! Stable Stirling model for the complex functional-equation factor throughout the sample-circle anchors. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open scoped Nat Real
open Complex Complex.Stirling

def stableChiExponent (s : ℂ) : ℂ :=
  s * ((Real.log (2 * π) : ℂ) + (π : ℂ) * I / 2) - logGammaStirling 1 s

theorem chi_stirling_product {s : ℂ} (hs : 0 < s.re) (ht : 0 < s.im) :
    chi s * (1 + exp ((π : ℂ) * I * s)) =
      exp (stableChiExponent s - logGammaRemainderIoi 1 s) := by
  have ho (n : ℕ) : s ≠ 2 * n + 1 := by
    intro h
    have hm := congrArg Complex.im h
    norm_num [Complex.add_im, Complex.mul_im] at hm
    linarith
  let z : ℂ := (π : ℂ) * s / 2
  have hexp : exp (z * I) * (2 * cos z) = 1 + exp ((π : ℂ) * I * s) := by
    rw [Complex.two_cos, mul_add, ← Complex.exp_add, ← Complex.exp_add,
      show z * I + -z * I = 0 by ring, Complex.exp_zero, add_comm]
    congr 2
    unfold z
    ring
  have hγ : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos hs
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  calc
    _ = exp (z * I) * (2 * (chi s * cos z)) := by rw [← hexp]; ring
    _ = exp (z * I) * (((2 * π : ℂ) ^ s) / Gamma s) := by
      rw [show chi s * cos z = (2 * π : ℂ) ^ s / (2 * Gamma s) by exact chi_mul_cos ho]
      field_simp
    _ = _ := by
      rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hπ),
        ← Complex.ofReal_log (by positivity), ← Complex.cexp_logGamma hs,
        ← Complex.exp_sub, ← Complex.exp_add, stableChiExponent,
        logGamma_eq_stirling_add_remainder (M := 1) (by norm_num) hs]
      congr 1
      unfold z
      ring

private theorem gamma_remainder_small {s : ℂ} (hs : 0 < s.re) (ht : (10^12 : ℝ) ≤ s.im) :
    ‖logGammaRemainderIoi 1 s‖ ≤ (1 / 10^24 : ℝ) := by
  have h := norm_logGammaRemainderIoi_le' (M := 1) (by norm_num) hs
  have hp : (6 : ℝ)^2 ≤ (2 * π)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.pi_gt_three]) 2
  have hcoef : (48 : ℝ) / (2 * (2 * π)^2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    norm_num at hp
    linarith
  have hsl : (10^12 : ℝ) ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rw [abs_of_nonneg (by linarith)] at h
    exact ht.trans h
  have hsq : (10^24 : ℝ) ≤ ‖s‖^2 := by
    rw [show (10^24 : ℝ) = (10^12)^2 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10^12) hsl 2
  apply h.trans
  norm_num [logGammaRemainderNormBound, Nat.factorial, zpow_neg]
  calc
    _ ≤ 1 * (10^24 : ℝ)⁻¹ := by
      apply mul_le_mul hcoef (inv_anti₀ (by norm_num) hsq)
      · positivity
      · norm_num
    _ = _ := by norm_num

private theorem denominator_small {s : ℂ} (ht : (10^12 : ℝ) ≤ s.im) :
    ‖exp ((π : ℂ) * I * s)‖ ≤ (1 / 10^26 : ℝ) := by
  have hp : (100 : ℝ) ≤ π * s.im := by
    calc
      (100 : ℝ) ≤ 3 * s.im := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by linarith)
  have hpow : (2 : ℝ)^100 ≤ Real.exp 100 := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 100
  rw [Complex.norm_exp,
    show ((π : ℂ) * I * s).re = -(π * s.im) by simp [Complex.mul_re, Complex.mul_im]]
  calc
    _ ≤ Real.exp (-100) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 100)⁻¹ := Real.exp_neg _
    _ ≤ ((2 : ℝ)^100)⁻¹ := inv_anti₀ (by norm_num) hpow
    _ ≤ _ := by norm_num

theorem chi_stirling_model_error {s : ℂ} (hs : 0 < s.re) (ht : (10^12 : ℝ) ≤ s.im)
    (h : ‖exp (stableChiExponent s)‖ ≤ 1) :
    ‖chi s - exp (stableChiExponent s)‖ ≤ (1 / 10^23 : ℝ) := by
  let d := exp ((π : ℂ) * I * s)
  let a := exp (stableChiExponent s)
  let r := logGammaRemainderIoi 1 s
  have hd : ‖d‖ ≤ (1 / 10^26 : ℝ) := denominator_small ht
  have hden : (1 / 2 : ℝ) ≤ ‖(1 : ℂ) + d‖ := by
    have h' := norm_sub_le ((1 : ℂ) + d) d
    rw [add_sub_cancel_right, norm_one] at h'
    linarith
  have hr : ‖r‖ ≤ (1 / 10^24 : ℝ) := gamma_remainder_small hs ht
  have he : ‖exp (-r) - 1‖ ≤ (2 / 10^24 : ℝ) := by
    have h' := Complex.norm_exp_sub_one_le (x := -r) (by rw [norm_neg]; linarith)
    rw [norm_neg] at h'
    linarith
  have hf : (chi s - a) * (1 + d) = a * (exp (-r) - 1 - d) := by
    rw [sub_mul, show chi s * (1 + d) = exp (stableChiExponent s - r) from
      chi_stirling_product hs (by linarith), sub_eq_add_neg (stableChiExponent s), Complex.exp_add]
    dsimp [a]
    ring
  have hg : ‖chi s - a‖ * ‖(1 : ℂ) + d‖ ≤ (3 / 10^24 : ℝ) := by
    rw [← norm_mul, hf, norm_mul]
    have h' := norm_sub_le (exp (-r) - 1) d
    have ht' : ‖exp (-r) - 1 - d‖ ≤ (3 / 10^24 : ℝ) := by linarith
    exact (mul_le_mul h ht' (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  nlinarith [mul_le_mul_of_nonneg_left hden (norm_nonneg (chi s - a))]

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
