import Sample8ChiStirling
import FirstSampleGridExp

/-! Binary-split rectangle for the actual sample-8 reflection factor. -/

open Lean Elab Term Meta BSN Enclosure

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open scoped Real
open Complex Complex.Stirling FVLT.PhaseAwarePanels.FirstSample

private def sigmaNumerator : ℕ := 996885007970071194189963489227714994920101432840
private def timeNumerator : ℕ := 3000175332798515898093313296176029020616639171213691073677964
private def anchorDenominator : ℕ := 10^48
private def inverseDenominator : ℕ := 12 * (sigmaNumerator^2 + timeNumerator^2)

private def sigma : ℝ := sfrac false sigmaNumerator anchorDenominator
private def time : ℝ := sfrac false timeNumerator anchorDenominator
private def sigmaMinusHalf : ℝ := sfrac false (2*sigmaNumerator-anchorDenominator) (2*anchorDenominator)
private def inverseRe : ℝ := sfrac false (sigmaNumerator*anchorDenominator) inverseDenominator
private def negInverseIm : ℝ := sfrac false (timeNumerator*anchorDenominator) inverseDenominator

private theorem anchor_literal : anchor = ⟨sigma, time⟩ := by
  apply Complex.ext <;> norm_num [anchor, sigma, time, sfrac, sigmaNumerator, timeNumerator, anchorDenominator]

private theorem stirling_one_explicit :
    logGammaStirling 1 anchor =
      (anchor - 1 / 2) * Complex.log anchor - anchor +
        (1 / 2 : ℂ) * (Real.log (2 * π) : ℂ) + (12 * anchor)⁻¹ := by
  rw [logGammaStirling, Finset.Icc_self, Finset.sum_singleton]
  norm_num [bernoulli_two, zpow_neg_one]
  ring

private theorem exponent_re : (stableChiExponent anchor).re =
    sigmaMinusHalf * (Real.log (2 * π) - (Complex.log ⟨sigma, time⟩).re) + sigma +
      time * ((Complex.log ⟨sigma, time⟩).im - sfrac false 1 2 * π) - inverseRe := by
  rw [stableChiExponent, stirling_one_explicit, anchor_literal]
  norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.inv_re, Complex.normSq_apply,
    sigma, time, sigmaMinusHalf, inverseRe, inverseDenominator, anchorDenominator,
    sigmaNumerator, timeNumerator, sfrac]
  ring

private theorem exponent_im : (stableChiExponent anchor).im =
    time * ((Real.log (2 * π) - (Complex.log ⟨sigma, time⟩).re) + sfrac false 1 1) +
      sigma * (sfrac false 1 2 * π) - sigmaMinusHalf * (Complex.log ⟨sigma, time⟩).im +
      negInverseIm := by
  rw [stableChiExponent, stirling_one_explicit, anchor_literal]
  norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.inv_im, Complex.normSq_apply,
    sigma, time, sigmaMinusHalf, negInverseIm, inverseDenominator, anchorDenominator,
    sigmaNumerator, timeNumerator, sfrac]
  ring

private meta def exponentNear : MetaM CNear := do
  let D := 10^43
  let a ← BSN.evalNat (mkConst ``sigmaNumerator)
  let b ← BSN.evalNat (mkConst ``timeNumerator)
  let d ← BSN.evalNat (mkConst ``anchorDenominator)
  let den := 12 * (a^2 + b^2)
  let p ← mkPiNear D
  let halfPi ← mulNear (← mkConstNear 1 2) p
  let logTwoPi ← mkLogImageNear (← mulNear (← mkConstNear 2 1) p) D
  let l ← cLogNear a b d D
  let g ← subNear logTwoPi l.re
  let t ← mkConstNear b d
  let sigma ← mkConstNear a d
  let sigmaMinusHalf ← mkConstNear (2*a-d) (2*d)
  let re ← addNear (← mulNear sigmaMinusHalf g) sigma
  let re ← addNear re (← mulNear t (← subNear l.im halfPi))
  let re ← subNear re (← mkConstNear (a*d) den)
  let im ← mulNear t (← addNear g (← mkConstNear 1 1))
  let im ← addNear im (← mulNear sigma halfPi)
  let im ← subNear im (← mulNear sigmaMinusHalf l.im)
  let im ← addNear im (← mkConstNear (b*d) den)
  return { re, im }

private meta def modelNear (imaginary : Bool) : MetaM RNear := do
  let e ← exponentNear
  let amplitude ← mkGridExpImageNear e.re (10^35)
  let phase ← if imaginary then mkSinImageNear e.im (10^31) else mkCosImageNear e.im (10^31)
  mulNear amplitude phase

elab "sample8ChiModelRe%" : term => return (← modelNear false).proof
elab "sample8ChiModelIm%" : term => return (← modelNear true).proof
elab "sample8ChiModelAmp%" : term =>
  return (← mkGridExpImageNear (← exponentNear).re (10^35)).proof

def chiCenter : ℂ :=
  ⟨-25475593805825202380219576 / 10^33, 1573401588590616983979954438 / 10^33⟩

private theorem model_re : |(exp (stableChiExponent anchor) - chiCenter).re| ≤ (1 / 10^23 : ℝ) := by
  have h := sample8ChiModelRe%
  rw [Complex.sub_re, Complex.exp_re, exponent_re, exponent_im, chiCenter]
  dsimp only [sigma, time, sigmaMinusHalf, inverseRe, negInverseIm, inverseDenominator,
    sigmaNumerator, timeNumerator, anchorDenominator]
  have ⟨hl, hu⟩ := abs_le.mp h
  rw [abs_le]
  norm_num [sfrac] at hl hu ⊢
  constructor <;> linarith [hl, hu]

private theorem model_im : |(exp (stableChiExponent anchor) - chiCenter).im| ≤ (1 / 10^23 : ℝ) := by
  have h := sample8ChiModelIm%
  rw [Complex.sub_im, Complex.exp_im, exponent_re, exponent_im, chiCenter]
  dsimp only [sigma, time, sigmaMinusHalf, inverseRe, negInverseIm, inverseDenominator,
    sigmaNumerator, timeNumerator, anchorDenominator]
  have ⟨hl, hu⟩ := abs_le.mp h
  rw [abs_le]
  norm_num [sfrac] at hl hu ⊢
  constructor <;> linarith [hl, hu]

theorem chi_anchor_disk : ‖chi anchor - chiCenter‖ ≤ (3 / 10^23 : ℝ) := by
  have hmodel : ‖exp (stableChiExponent anchor) - chiCenter‖ ≤ (2 / 10^23 : ℝ) :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [model_re, model_im])
  have hamp : ‖exp (stableChiExponent anchor)‖ ≤ (2 / 10^6 : ℝ) := by
    rw [Complex.norm_exp, exponent_re]
    dsimp only [sigma, time, sigmaMinusHalf, inverseRe, inverseDenominator,
      sigmaNumerator, timeNumerator, anchorDenominator]
    have ⟨_, hu⟩ := abs_le.mp (sample8ChiModelAmp%)
    norm_num [sfrac] at hu ⊢
    linarith
  have hnorm : ‖exp (stableChiExponent anchor)‖ ≤ 1 := hamp.trans (by norm_num)
  have herr := chi_stirling_model_error (s := anchor) (by norm_num [anchor]) (by norm_num [anchor]) hnorm
  rw [show chi anchor - chiCenter =
    (chi anchor - exp (stableChiExponent anchor)) + (exp (stableChiExponent anchor) - chiCenter) by ring]
  exact (norm_add_le _ _).trans (by linarith)

#print axioms chi_anchor_disk

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
