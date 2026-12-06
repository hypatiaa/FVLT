module
public import PanelIntegratedFinal
public import Enclosure.BinarySplit.Tactic.Enclosures
public import Mathlib.Tactic.FinCases

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section
/-! A wider-radius DFT budget from the unchanged first-panel midpoint and phase tables. -/

open Lean Elab Term Meta BSN Enclosure
open scoped BigOperators Real

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.WiderBudget

open Complex

private def sampleNumerators : Array (ℤ × ℤ) := #[
  (14741004337, 1082729565), (14724202165, 1152061079), (14689991375, 1221986823), (14638728283, 1289050479), 
  (14571379871, 1350355725), (14489256885, 1403908345), (14393389841, 1448991745), (14283298991, 1486321787), 
  (14154949885, 1517356927), (13998110071, 1541508353), (13794821963, 1549342069), (13524185831, 1510848113), 
  (13182244743, 1364906025), (12817935177, 1030549195), (12555103339, 459893487), (12552618595, -294848103), 
  (12907641539, -1079219281), (13623653333, -1739612727), (14734398587, -2102919087), (16097003779, -1759566691), 
  (17001061073, -559832613), (16918973669, 806611929), (16202647643, 1620019207), (15451962227, 1826993839), 
  (14933462063, 1711075555), (14645294221, 1501023039), (14511573465, 1300707081), (14467696805, 1140756157), 
  (14473657121, 1023672915), (14506682041, 944792557), (14553203101, 898982653), (14604163903, 881773035), 
  (14652902793, 889077393), (14694321829, 916882885), (14724548341, 961139001), (14740750269, 1017770301)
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
  342708947, 410436408, 289773214, 162681716, 77851019, 37884056, 22042890, 13689607, 8093126, 4500459, 2391298, 1227557, 609167, 290592, 132432, 57424, 23651, 9253, 3442, 1219, 412, 133, 42, 13, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1
]

private def sampleScale : ℕ := 2 * 10^10
private def phaseScale : ℕ := 10^18
private def dftScale : ℕ := 36 * sampleScale * phaseScale

private def mid (j : Fin 36) : ℤ × ℤ := sampleNumerators[j.val]!
private def phasePair (j : Fin 36) : ℤ × ℤ := phaseNumerators[j.val]!

def localCenter (j : Fin 36) : ℂ :=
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

elab "widerPhaseCosNear%" j:num : term => phaseNear j.getNat false
elab "widerPhaseSinNear%" j:num : term => phaseNear j.getNat true

private theorem phase_center_disk (j : Fin 36) :
    ‖(sampleRoot ^ j.val)⁻¹ - phaseCenter j‖ ≤ (2 / 10^18 : ℝ) := by
  fin_cases j
  · exact (phaseRow 0 (widerPhaseCosNear% 0) (widerPhaseSinNear% 0)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 1 (widerPhaseCosNear% 1) (widerPhaseSinNear% 1)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 2 (widerPhaseCosNear% 2) (widerPhaseSinNear% 2)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 3 (widerPhaseCosNear% 3) (widerPhaseSinNear% 3)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 4 (widerPhaseCosNear% 4) (widerPhaseSinNear% 4)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 5 (widerPhaseCosNear% 5) (widerPhaseSinNear% 5)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 6 (widerPhaseCosNear% 6) (widerPhaseSinNear% 6)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 7 (widerPhaseCosNear% 7) (widerPhaseSinNear% 7)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 8 (widerPhaseCosNear% 8) (widerPhaseSinNear% 8)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 9 (widerPhaseCosNear% 9) (widerPhaseSinNear% 9)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 10 (widerPhaseCosNear% 10) (widerPhaseSinNear% 10)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 11 (widerPhaseCosNear% 11) (widerPhaseSinNear% 11)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 12 (widerPhaseCosNear% 12) (widerPhaseSinNear% 12)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 13 (widerPhaseCosNear% 13) (widerPhaseSinNear% 13)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 14 (widerPhaseCosNear% 14) (widerPhaseSinNear% 14)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 15 (widerPhaseCosNear% 15) (widerPhaseSinNear% 15)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 16 (widerPhaseCosNear% 16) (widerPhaseSinNear% 16)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 17 (widerPhaseCosNear% 17) (widerPhaseSinNear% 17)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 18 (widerPhaseCosNear% 18) (widerPhaseSinNear% 18)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 19 (widerPhaseCosNear% 19) (widerPhaseSinNear% 19)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 20 (widerPhaseCosNear% 20) (widerPhaseSinNear% 20)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 21 (widerPhaseCosNear% 21) (widerPhaseSinNear% 21)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 22 (widerPhaseCosNear% 22) (widerPhaseSinNear% 22)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 23 (widerPhaseCosNear% 23) (widerPhaseSinNear% 23)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 24 (widerPhaseCosNear% 24) (widerPhaseSinNear% 24)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 25 (widerPhaseCosNear% 25) (widerPhaseSinNear% 25)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 26 (widerPhaseCosNear% 26) (widerPhaseSinNear% 26)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 27 (widerPhaseCosNear% 27) (widerPhaseSinNear% 27)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 28 (widerPhaseCosNear% 28) (widerPhaseSinNear% 28)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 29 (widerPhaseCosNear% 29) (widerPhaseSinNear% 29)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 30 (widerPhaseCosNear% 30) (widerPhaseSinNear% 30)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 31 (widerPhaseCosNear% 31) (widerPhaseSinNear% 31)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 32 (widerPhaseCosNear% 32) (widerPhaseSinNear% 32)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 33 (widerPhaseCosNear% 33) (widerPhaseSinNear% 33)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 34 (widerPhaseCosNear% 34) (widerPhaseSinNear% 34)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])
  · exact (phaseRow 35 (widerPhaseCosNear% 35) (widerPhaseSinNear% 35)).trans (by norm_num [phaseCenter, phasePair, phaseNumerators, phaseScale, sfrac])

private def modeIndex (j k : Fin 36) : Fin 36 := ⟨(j.val*k.val)%36, Nat.mod_lt _ (by decide)⟩

private theorem phase_reduces (j k : Fin 36) :
    sampleRoot ^ (j.val*k.val) = sampleRoot ^ (modeIndex j k).val := by
  have hp : IsPrimitiveRoot sampleRoot 36 := Complex.isPrimitiveRoot_exp 36 (by decide)
  have h := pow_mod_orderOf sampleRoot (j.val*k.val)
  rw [← hp.eq_orderOf] at h
  exact h.symm

private def modelDFT (k : Fin 36) : ℂ :=
  (36 : ℂ)⁻¹ * ∑ j : Fin 36, localCenter j * phaseCenter (modeIndex j k)

private theorem sample_center_norm (j : Fin 36) : ‖localCenter j‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [localCenter, mid, sampleNumerators, sampleScale]

theorem candidate_model_disk (k : Fin 36) :
    ‖candidateDFT localCenter k - modelDFT k‖ ≤ (4 / 10^18 : ℝ) := by
  rw [candidateDFT, modelDFT, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  have ht : ‖∑ j : Fin 36, (localCenter j / sampleRoot ^ (j.val*k.val) -
      localCenter j * phaseCenter (modeIndex j k))‖ ≤ (36 : ℝ) * (4 / 10^18) := by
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
  simp only [localCenter, phaseCenter]
  ring

private theorem model_im (k : Fin 36) : (modelDFT k).im = DFTim k / (dftScale : ℝ) := by
  rw [modelDFT, Complex.mul_im]
  norm_num [Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.im_sum, DFTim, dftScale]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [localCenter, phaseCenter]
  ring

def caps (j : Fin 35) : ℤ := modeCaps[j.val]!

theorem int_caps_nonneg (j : Fin 35) : 0 ≤ caps j := by
  revert j
  decide

private theorem int_caps_check (j : Fin 35) :
    (DFTre j.succ ^ 2 + DFTim j.succ ^ 2) * 19 ^ (2*(j.val+1)) * 10^20 ≤
      caps j ^ 2 * (dftScale : ℤ)^2 * 20 ^ (2*(j.val+1)) := by
  revert j
  decide

private theorem int_anchor_check :
    (72552 : ℤ) ^ 2 * (dftScale : ℤ)^2 ≤ (DFTre 0 ^ 2 + DFTim 0 ^ 2) * 10^10 := by decide

private theorem model_anchor_lower : (72552 / 100000 : ℝ) ≤ ‖modelDFT 0‖ := by
  have h : (72552 : ℝ)^2 * (dftScale : ℝ)^2 ≤
    ((DFTre 0 : ℝ)^2 + (DFTim 0 : ℝ)^2) * 10^10 := by exact_mod_cast int_anchor_check
  have hDs : 0 < (dftScale : ℝ) := by norm_num [dftScale, sampleScale, phaseScale]
  have hsq : (72552 / 100000 : ℝ)^2 ≤ ‖modelDFT 0‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, model_re, model_im, ← pow_two, ← pow_two]
    simp only [div_pow, ← add_div]
    rw [le_div_iff₀ (by positivity)]
    linarith
  nlinarith [norm_nonneg (modelDFT 0)]

private theorem model_mode_cap (j : Fin 35) :
    ‖dampedMode modelDFT j‖ ≤ (caps j : ℝ) / 10^10 := by
  let k := j.val + 1
  have h : ((DFTre j.succ : ℝ)^2 + (DFTim j.succ : ℝ)^2) * 19 ^ (2*k) * 10^20 ≤
        (caps j : ℝ)^2 * (dftScale : ℝ)^2 * 20 ^ (2*k) := by exact_mod_cast int_caps_check j
  have hd : 0 < (dftScale : ℝ) := by norm_num [dftScale, sampleScale, phaseScale]
  have hc : 0 ≤ (caps j : ℝ) / 10^10 := by exact div_nonneg (by exact_mod_cast int_caps_nonneg j) (by norm_num)
  have hsq : ‖dampedMode modelDFT j‖^2 ≤ ((caps j : ℝ) / 10^10)^2 := by
    rw [dampedMode, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (show (0 : ℝ) ≤ 19/20 by norm_num), mul_pow,
      Complex.sq_norm, Complex.normSq_apply, model_re, model_im, ← pow_two, ← pow_two]
    change ((19 / 20 : ℝ)^k)^2 * _ ≤ _
    rw [show ((19 / 20 : ℝ)^k)^2 = 19^(2*k)/20^(2*k) by
      rw [← pow_mul, Nat.mul_comm k 2, div_pow]]
    simp only [div_pow, ← add_div]
    field_simp
    nlinarith
  nlinarith [norm_nonneg (dampedMode modelDFT j)]

private theorem localCenter_eq : localCenter = recordedSampleCenter := by
  rfl

/-- The old 19/20-damped caps, preserved mode by mode for wider evaluation. -/
theorem certifiedDampedMode (j : Fin 35) :
    ‖dampedMode sampleDFT j‖ ≤ ((caps j : ℝ) + 2) / 10^10 := by
  have hs := sampleDFT_disk PanelBatch.everySampleDisk_certified j.succ
  have hm := candidate_model_disk j.succ
  rw [localCenter_eq] at hm
  have he : ‖sampleDFT j.succ - modelDFT j.succ‖ ≤ (2 / 10^10 : ℝ) := by
    rw [show sampleDFT j.succ - modelDFT j.succ =
      (sampleDFT j.succ - candidateDFT recordedSampleCenter j.succ) +
        (candidateDFT recordedSampleCenter j.succ - modelDFT j.succ) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hd : ‖dampedMode sampleDFT j - dampedMode modelDFT j‖ ≤ (2 / 10^10 : ℝ) := by
    rw [dampedMode, dampedMode, ← mul_sub, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 19/20 by norm_num)]
    have hp : (19 / 20 : ℝ) ^ (j.val+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simpa using mul_le_mul hp he (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  linarith [norm_sub_norm_le (dampedMode sampleDFT j) (dampedMode modelDFT j), model_mode_cap j]

theorem sampleConstantLower : (7255 / 10000 : ℝ) ≤ ‖sampleDFT 0‖ := by
  have hm := candidate_model_disk 0
  rw [localCenter_eq] at hm
  have hs := sampleDFT_disk PanelBatch.everySampleDisk_certified 0
  have h₁ := norm_sub_norm_le (modelDFT 0) (candidateDFT recordedSampleCenter 0)
  have h₂ := norm_sub_norm_le (candidateDFT recordedSampleCenter 0) (sampleDFT 0)
  rw [norm_sub_rev] at h₁ h₂
  linarith [model_anchor_lower]

/-- Common-denominator check at the wider normalized radius. -/
theorem weightedCapSumInteger :
    (∑ j : Fin 35, (caps j + 2) * (1259 : ℤ) ^ (j.val+1) * 950 ^ (35-(j.val+1))) * 1000 ≤
      (349 : ℤ) * 10^10 * 950^35 := by
  decide

end FVLT.PhaseAwarePanels.FirstPanel.WiderBudget

