import NextPanelSampleTransfer
import Enclosure.BinarySplit.Tactic.Enclosures
import Mathlib.Tactic.FinCases

/-! Integer centers for the recorded sample boxes and their folded DFT budget. -/

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators Real

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel

open Complex

private def sampleNumerators : Array (ℤ × ℤ) := #[
  (14602425527, 2002148891),
  (14567502266, 2086570415),
  (14509321684, 2161615786),
  (14428352932, 2220896921),
  (14326772245, 2257024992),
  (14209213569, 2261933526),
  (14083601945, 2227618697),
  (13961843506, 2147487159),
  (13859906672, 2018385020),
  (13796600387, 1842949399),
  (13790584861, 1631001787),
  (13856856523, 1397784708),
  (14007581344, 1158545611),
  (14263109249, 926801023),
  (14668849675, 731907039),
  (15295932475, 673503848),
  (16141279565, 1016987408),
  (16809443514, 2088076056),
  (16535198579, 3605231253),
  (15228073541, 4535474552),
  (13802304129, 4364919172),
  (12973256640, 3560350558),
  (12757974925, 2703693739),
  (12909130712, 2056481243),
  (13207760976, 1659131935),
  (13520561315, 1460602340),
  (13788139375, 1389591204),
  (13998052703, 1387829132),
  (14159197186, 1419405905),
  (14284866668, 1466941227),
  (14385312987, 1523960605),
  (14466332067, 1588794085),
  (14530209791, 1661118545),
  (14577036748, 1740400560),
  (14605734443, 1825328937),
  (14614734373, 1913654445)
]
private def phaseNumerators : Array (ℤ × ℤ) := #[
  (1000000000000000000, 0), (984807753012208059, -173648177666930349), (939692620785908384, -342020143325668733), (866025403784438647, -500000000000000000), 
  (766044443118978035, -642787609686539326), (642787609686539326, -766044443118978035), (500000000000000000, -866025403784438647), (342020143325668733, -939692620785908384), 
  (173648177666930349, -984807753012208059), (0, -1000000000000000000), (-173648177666930349, -984807753012208059), (-342020143325668733, -939692620785908384), 
  (-500000000000000000, -866025403784438647), (-642787609686539326, -766044443118978035), (-766044443118978035, -642787609686539326), (-866025403784438647, -500000000000000000), 
  (-939692620785908384, -342020143325668733), (-984807753012208059, -173648177666930349), (-1000000000000000000, 0), (-984807753012208059, 173648177666930349), 
  (-939692620785908384, 342020143325668733), (-866025403784438647, 500000000000000000), (-766044443118978035, 642787609686539326), (-642787609686539326, 766044443118978035), 
  (-500000000000000000, 866025403784438647), (-342020143325668733, 939692620785908384), (-173648177666930349, 984807753012208059), (0, 1000000000000000000), 
  (173648177666930349, 984807753012208059), (342020143325668733, 939692620785908384), (500000000000000000, 866025403784438647), (642787609686539326, 766044443118978035), 
  (766044443118978035, 642787609686539326), (866025403784438647, 500000000000000000), (939692620785908384, 342020143325668733), (984807753012208059, 173648177666930349)
]
private def modeCaps : Array ℤ := #[
  154119187, 677012268, 648829392, 532040128, 419453322, 317807695, 233749633, 169180741, 120999407, 85229835, 58753512, 39367889, 25474936, 15831288, 9407596, 5330707, 2876377, 1477673, 723193, 337577, 150504, 64193, 26231, 10282, 3871, 1410, 475, 175, 10, 16, 25, 67, 56, 77, 221
]

private def sampleScale : ℕ := 2 * 10^10
private def phaseScale : ℕ := 10^18
private def dftScale : ℕ := 36 * sampleScale * phaseScale

private def mid (j : Fin 36) : ℤ × ℤ := sampleNumerators[j.val]!
private def phasePair (j : Fin 36) : ℤ × ℤ := phaseNumerators[j.val]!

def recordedSampleCenter (j : Fin 36) : ℂ :=
  ⟨(mid j).1 / sampleScale, (mid j).2 / sampleScale⟩

private def phaseCenter (j : Fin 36) : ℂ :=
  ⟨(phasePair j).1 / phaseScale, (phasePair j).2 / phaseScale⟩

private def phaseAngle (j : ℕ) : ℝ := sfrac false j 18 * π

private theorem inv_root_pow (n : ℕ) :
    (sampleRoot ^ n)⁻¹ = exp (-(phaseAngle n : ℂ) * I) := by
  rw [sampleRoot, ← Complex.exp_nat_mul, ← Complex.exp_neg, phaseAngle]
  congr 1
  norm_num [sfrac]
  ring

private theorem phaseRow (j : Fin 36) {cr ci rc ri : ℝ}
    (hc : |Real.cos (phaseAngle j.val) - cr| ≤ rc)
    (hi : |Real.sin (phaseAngle j.val) - ci| ≤ ri) :
    ‖(sampleRoot ^ j.val)⁻¹ - phaseCenter j‖ ≤
      rc + ri + |cr - (phaseCenter j).re| + |-ci - (phaseCenter j).im| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, inv_root_pow, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  have hr := (abs_sub_le (Real.cos (phaseAngle j.val)) cr (phaseCenter j).re).trans (add_le_add hc le_rfl)
  have hsin : |-Real.sin (phaseAngle j.val) - (-ci)| ≤ ri := by
    rw [show -Real.sin (phaseAngle j.val) - (-ci) = -(Real.sin (phaseAngle j.val) - ci) by ring,
      abs_neg]
    exact hi
  exact add_le_add hr ((abs_sub_le _ (-ci) _).trans (add_le_add hsin le_rfl)) |>.trans_eq (by ring)

private meta def phaseNear (j : Nat) (sine : Bool) : MetaM Expr := do
  let D := 10^24
  let angle ← mulNear (← mkConstNear j 18) (← mkPiNear D)
  let h ← if sine then mkSinImageNear angle D else mkCosImageNear angle D
  return h.proof

elab "nextPhaseCosNear%" j:num : term => phaseNear j.getNat false
elab "nextPhaseSinNear%" j:num : term => phaseNear j.getNat true

private theorem phase_center_disk (j : Fin 36) :
    ‖(sampleRoot ^ j.val)⁻¹ - phaseCenter j‖ ≤ (2 / 10^18 : ℝ) := by
  fin_cases j
  · exact (phaseRow 0 (nextPhaseCosNear% 0) (nextPhaseSinNear% 0)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 1 (nextPhaseCosNear% 1) (nextPhaseSinNear% 1)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 2 (nextPhaseCosNear% 2) (nextPhaseSinNear% 2)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 3 (nextPhaseCosNear% 3) (nextPhaseSinNear% 3)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 4 (nextPhaseCosNear% 4) (nextPhaseSinNear% 4)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 5 (nextPhaseCosNear% 5) (nextPhaseSinNear% 5)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 6 (nextPhaseCosNear% 6) (nextPhaseSinNear% 6)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 7 (nextPhaseCosNear% 7) (nextPhaseSinNear% 7)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 8 (nextPhaseCosNear% 8) (nextPhaseSinNear% 8)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 9 (nextPhaseCosNear% 9) (nextPhaseSinNear% 9)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 10 (nextPhaseCosNear% 10) (nextPhaseSinNear% 10)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 11 (nextPhaseCosNear% 11) (nextPhaseSinNear% 11)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 12 (nextPhaseCosNear% 12) (nextPhaseSinNear% 12)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 13 (nextPhaseCosNear% 13) (nextPhaseSinNear% 13)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 14 (nextPhaseCosNear% 14) (nextPhaseSinNear% 14)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 15 (nextPhaseCosNear% 15) (nextPhaseSinNear% 15)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 16 (nextPhaseCosNear% 16) (nextPhaseSinNear% 16)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 17 (nextPhaseCosNear% 17) (nextPhaseSinNear% 17)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 18 (nextPhaseCosNear% 18) (nextPhaseSinNear% 18)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 19 (nextPhaseCosNear% 19) (nextPhaseSinNear% 19)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 20 (nextPhaseCosNear% 20) (nextPhaseSinNear% 20)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 21 (nextPhaseCosNear% 21) (nextPhaseSinNear% 21)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 22 (nextPhaseCosNear% 22) (nextPhaseSinNear% 22)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 23 (nextPhaseCosNear% 23) (nextPhaseSinNear% 23)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 24 (nextPhaseCosNear% 24) (nextPhaseSinNear% 24)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 25 (nextPhaseCosNear% 25) (nextPhaseSinNear% 25)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 26 (nextPhaseCosNear% 26) (nextPhaseSinNear% 26)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 27 (nextPhaseCosNear% 27) (nextPhaseSinNear% 27)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 28 (nextPhaseCosNear% 28) (nextPhaseSinNear% 28)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 29 (nextPhaseCosNear% 29) (nextPhaseSinNear% 29)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 30 (nextPhaseCosNear% 30) (nextPhaseSinNear% 30)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 31 (nextPhaseCosNear% 31) (nextPhaseSinNear% 31)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 32 (nextPhaseCosNear% 32) (nextPhaseSinNear% 32)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 33 (nextPhaseCosNear% 33) (nextPhaseSinNear% 33)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 34 (nextPhaseCosNear% 34) (nextPhaseSinNear% 34)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 35 (nextPhaseCosNear% 35) (nextPhaseSinNear% 35)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])

private def modeIndex (j k : Fin 36) : Fin 36 := ⟨(j.val*k.val)%36, Nat.mod_lt _ (by decide)⟩

private theorem phase_reduces (j k : Fin 36) :
    sampleRoot ^ (j.val*k.val) = sampleRoot ^ (modeIndex j k).val := by
  have hp : IsPrimitiveRoot sampleRoot 36 := Complex.isPrimitiveRoot_exp 36 (by decide)
  have h := pow_mod_orderOf sampleRoot (j.val*k.val)
  rw [← hp.eq_orderOf] at h
  exact h.symm

private def modelDFT (k : Fin 36) : ℂ :=
  (36 : ℂ)⁻¹ * ∑ j : Fin 36, recordedSampleCenter j * phaseCenter (modeIndex j k)

private theorem sample_center_norm (j : Fin 36) : ‖recordedSampleCenter j‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [recordedSampleCenter, mid, sampleNumerators, sampleScale]

theorem candidate_model_disk (k : Fin 36) :
    ‖candidateDFT recordedSampleCenter k - modelDFT k‖ ≤ (4 / 10^18 : ℝ) := by
  rw [candidateDFT, modelDFT, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have ht : ‖∑ j : Fin 36, (recordedSampleCenter j / sampleRoot ^ (j.val*k.val) -
      recordedSampleCenter j * phaseCenter (modeIndex j k))‖ ≤ (36 : ℝ) * (4 / 10^18) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin 36, (4 / 10^18 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [div_eq_mul_inv, phase_reduces, ← mul_sub, norm_mul]
        exact (mul_le_mul (sample_center_norm j) (phase_center_disk (modeIndex j k))
          (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
      _ = _ := by simp
  rw [show ‖(36 : ℂ)⁻¹‖ = (36 : ℝ)⁻¹ by norm_num [norm_inv]]
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)

private def DFTre (k : Fin 36) : ℤ :=
  ∑ j : Fin 36, ((mid j).1 * (phasePair (modeIndex j k)).1 - (mid j).2 * (phasePair (modeIndex j k)).2)
private def DFTim (k : Fin 36) : ℤ :=
  ∑ j : Fin 36, ((mid j).1 * (phasePair (modeIndex j k)).2 + (mid j).2 * (phasePair (modeIndex j k)).1)

private theorem model_re (k : Fin 36) : (modelDFT k).re = DFTre k / (dftScale : ℝ) := by
  rw [modelDFT, Complex.mul_re]
  norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.re_sum, DFTre, dftScale]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [recordedSampleCenter, phaseCenter]
  ring

private theorem model_im (k : Fin 36) : (modelDFT k).im = DFTim k / (dftScale : ℝ) := by
  rw [modelDFT, Complex.mul_im]
  norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.im_sum, DFTim, dftScale]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [recordedSampleCenter, phaseCenter]
  ring

private def caps (j : Fin 35) : ℤ := modeCaps[j.val]!

private theorem int_caps_nonneg (j : Fin 35) : 0 ≤ caps j := by
  revert j
  decide

private theorem int_caps_check (j : Fin 35) :
    (DFTre j.succ ^ 2 + DFTim j.succ ^ 2) * 63 ^ (2*(j.val+1)) * 10^20 ≤
      caps j ^ 2 * (dftScale : ℤ)^2 * 50 ^ (2*(j.val+1)) := by
  revert j
  decide

private theorem int_anchor_check :
    (72270 : ℤ) ^ 2 * (dftScale : ℤ)^2 ≤ (DFTre 0 ^ 2 + DFTim 0 ^ 2) * 10^10 := by decide

private theorem int_cap_total : (∑ j : Fin 35, caps j) = 3518259969 := by decide

private theorem model_anchor_lower : (72270 / 100000 : ℝ) ≤ ‖modelDFT 0‖ := by
  have h : (72270 : ℝ)^2 * (dftScale : ℝ)^2 ≤
    ((DFTre 0 : ℝ)^2 + (DFTim 0 : ℝ)^2) * 10^10 := by exact_mod_cast int_anchor_check
  have hDs : 0 < (dftScale : ℝ) := by norm_num [dftScale, sampleScale, phaseScale]
  have hsq : (72270 / 100000 : ℝ)^2 ≤ ‖modelDFT 0‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, model_re, model_im, ← pow_two, ← pow_two]
    simp only [div_pow, ← add_div]
    rw [le_div_iff₀ (by positivity)]
    linarith
  nlinarith [norm_nonneg (modelDFT 0)]

private theorem model_mode_cap (j : Fin 35) :
    ‖dampedMode modelDFT j‖ ≤ (caps j : ℝ) / 10^10 := by
  let k := j.val + 1
  have h : ((DFTre j.succ : ℝ)^2 + (DFTim j.succ : ℝ)^2) * 63 ^ (2*k) * 10^20 ≤
        (caps j : ℝ)^2 * (dftScale : ℝ)^2 * 50 ^ (2*k) := by exact_mod_cast int_caps_check j
  have hd : 0 < (dftScale : ℝ) := by norm_num [dftScale, sampleScale, phaseScale]
  have hc : 0 ≤ (caps j : ℝ) / 10^10 := by exact div_nonneg (by exact_mod_cast int_caps_nonneg j) (by norm_num)
  have hsq : ‖dampedMode modelDFT j‖^2 ≤ ((caps j : ℝ) / 10^10)^2 := by
    rw [dampedMode, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 63/50 by norm_num), mul_pow,
      Complex.sq_norm, Complex.normSq_apply, model_re, model_im, ← pow_two, ← pow_two]
    change ((63 / 50 : ℝ)^k)^2 * _ ≤ _
    rw [show ((63 / 50 : ℝ)^k)^2 = 63^(2*k)/50^(2*k) by
      rw [← pow_mul, Nat.mul_comm k 2, div_pow]]
    simp only [div_pow, ← add_div]
    field_simp
    nlinarith
  nlinarith [norm_nonneg (dampedMode modelDFT j)]


theorem actual_modes_bound
    (h : ∀ j, ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ)) :
    (72/100 : ℝ) ≤ ‖sampleDFT 0‖ ∧ ∑ j : Fin 35, ‖dampedMode sampleDFT j‖ ≤ (44/100 : ℝ) := by
  have hcompare (k : Fin 36) : ‖sampleDFT k - modelDFT k‖ ≤ (5/10^6 + 4/10^18 : ℝ) := by
    rw [show sampleDFT k - modelDFT k = (sampleDFT k - candidateDFT recordedSampleCenter k) +
      (candidateDFT recordedSampleCenter k - modelDFT k) by ring]
    exact (norm_add_le _ _).trans (add_le_add (sampleDFT_disk h k) (candidate_model_disk k))
  constructor
  · have hi := norm_sub_norm_le (modelDFT 0) (sampleDFT 0)
    rw [norm_sub_rev] at hi
    linarith [model_anchor_lower, hcompare 0]
  · have hrow (j : Fin 35) : ‖dampedMode sampleDFT j‖ ≤ (caps j : ℝ) / 10^10 +
        (5/10^6 + 4/10^18 : ℝ) * (63/50 : ℝ)^(j.val+1) := by
      have hd : ‖dampedMode sampleDFT j - dampedMode modelDFT j‖ ≤
          (5/10^6 + 4/10^18 : ℝ) * (63/50 : ℝ)^(j.val+1) := by
        rw [dampedMode, dampedMode, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num : 0 ≤ (63/50 : ℝ)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hcompare j.succ) (by positivity)
      linarith [norm_sub_norm_le (dampedMode sampleDFT j) (dampedMode modelDFT j), model_mode_cap j]
    refine (Finset.sum_le_sum (fun j _ => hrow j)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Int.cast_sum, int_cap_total, ← Finset.mul_sum]
    have hweights : ∑ j : Fin 35, (63/50 : ℝ)^(j.val+1) ≤ 15800 := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (63/50 : ℝ)^(j+1)) 35]
      simp_rw [pow_succ]
      rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (63/50 : ℝ) ≠ 1)]
      norm_num
    nlinarith

end FVLT.PhaseAwarePanels.NextPanel
