import PanelComplexFactors
import FirstPanelRecordedBudget

/-! Compose the verified Riemann–Siegel inputs at all indexed anchors. -/

open scoped Real

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

open Complex Zeta.RiemannSiegel
open FirstSample (eulerThree rsSum rsMain rsTail)

def crossing : ℝ := 1382017 / 2

def DirectSumDisks : Prop :=
  ∀ j, ‖rsSum (anchor j) 691008 - directSumCenter j‖ ≤ (1/10^12 : ℝ)

def ReflectedSumDisks : Prop :=
  ∀ j, ‖rsSum (reflectedAnchor j) 691008 - reflectedSumCenter j‖ ≤ (1/10^12 : ℝ)

def DirectContourDisks : Prop :=
  ∀ j, ‖contourIntegral (anchor j) crossing - directGridCenter j‖ ≤ (3/10^14 : ℝ)

def ReflectedContourDisks : Prop :=
  ∀ j, ‖contourIntegral (reflectedAnchor j) crossing - reflectedGridCenter j‖ ≤ (3/10^14 : ℝ)

private def directDifference (j : Fin 36) : ℂ := directSumCenter j - directGridCenter j
private def reflectedDifference (j : Fin 36) : ℂ := star (reflectedSumCenter j - reflectedGridCenter j)
private def zetaModel (j : Fin 36) : ℂ := directDifference j + chiCenter j * reflectedDifference j

private theorem anchor_contours (j : Fin 36) :
    principalThree (anchor j) = eulerThree (anchor j) *
      ((rsSum (anchor j) 691008 - contourIntegral (anchor j) crossing) +
        chi (anchor j) * star
          (rsSum (reflectedAnchor j) 691008 - contourIntegral (reflectedAnchor j) crossing)) := by
  rw [anchor_rs, rsMain, rsTail, mirrorContourIntegral]
  rw [show ((691008 : ℕ) : ℝ) + 1 / 2 = crossing by norm_num [crossing]]
  rw [star_sub]
  unfold reflectedAnchor
  change _ = eulerThree (anchor j) *
    ((rsSum (anchor j) 691008 - contourIntegral (anchor j) crossing) +
      chi (anchor j) * ((starRingEnd ℂ) (rsSum ((starRingEnd ℂ) (1 - anchor j)) 691008) -
        (starRingEnd ℂ) (contourIntegral ((starRingEnd ℂ) (1 - anchor j)) crossing)))
  ring

private theorem disk_product {x y a b : ℂ} {dx dy A B : ℝ}
    (hx : ‖x-a‖ ≤ dx) (hy : ‖y-b‖ ≤ dy) (ha : ‖x‖ ≤ A) (hb : ‖b‖ ≤ B) :
    ‖x*y-a*b‖ ≤ A*dy + dx*B := by
  rw [show x*y-a*b = x*(y-b)+(x-a)*b by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul ha hy (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hx hb (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem disk_difference {x y a b : ℂ} {dx dy : ℝ}
    (hx : ‖x-a‖ ≤ dx) (hy : ‖y-b‖ ≤ dy) : ‖(x-y)-(a-b)‖ ≤ dx+dy := by
  rw [show (x-y)-(a-b) = (x-a)-(y-b) by ring]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

private theorem reflected_difference_norm (j : Fin 36) : ‖reflectedDifference j‖ ≤ 10000 := by
  rw [reflectedDifference, norm_star]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [reflectedSumCenter, reflectedSumNumerators, reflectedGridCenter,
    reflectedGridNumerators, rationalCenter, Complex.sub_re, Complex.sub_im]

private theorem zeta_model_norm (j : Fin 36) : ‖zetaModel j‖ ≤ 10000 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [zetaModel, directDifference, reflectedDifference, directSumCenter,
    reflectedSumCenter, directGridCenter, reflectedGridCenter, chiCenter, rationalCenter,
    directSumNumerators, reflectedSumNumerators, directGridNumerators, reflectedGridNumerators,
    chiNumerators, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private theorem principal_model_close (j : Fin 36) :
    ‖eulerCenter j * zetaModel j - principalCenter j‖ ≤ (1/10^13 : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [zetaModel, directDifference, reflectedDifference, directSumCenter,
    reflectedSumCenter, directGridCenter, reflectedGridCenter, chiCenter, eulerCenter,
    principalCenter, rationalCenter, directSumNumerators, reflectedSumNumerators,
    directGridNumerators, reflectedGridNumerators, chiNumerators, eulerNumerators,
    principalNumerators, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private def recordedNumerators : Array (ℤ × ℤ) := #[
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

private theorem recorded_center (j : Fin 36) :
    recordedSampleCenter j = rationalCenter (2*10^10) recordedNumerators[j.val]! := rfl

private theorem principal_center_close (j : Fin 36) :
    ‖principalCenter j - recordedSampleCenter j‖ ≤ (8/10^11 : ℝ) := by
  have h : ‖principalCenter j - recordedSampleCenter j‖^2 ≤ (8/10^11 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, recorded_center]
    fin_cases j <;> norm_num [principalCenter, principalNumerators, recordedNumerators,
      rationalCenter, Complex.sub_re, Complex.sub_im]
  nlinarith [norm_nonneg (principalCenter j - recordedSampleCenter j)]

/-- The complete numerical data for the short sums and contours imply every original
sample disk. No RH or GRH term enters this assembly. -/
theorem all_sample_disks (hd : DirectSumDisks) (hr : ReflectedSumDisks)
    (hgd : DirectContourDisks) (hgr : ReflectedContourDisks) (j : Fin 36) :
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (1/10^10 : ℝ) := by
  let p := rsSum (anchor j) 691008 - contourIntegral (anchor j) crossing
  let r := star (rsSum (reflectedAnchor j) 691008 - contourIntegral (reflectedAnchor j) crossing)
  have hp : ‖p-directDifference j‖ ≤ (2/10^12 : ℝ) :=
    (disk_difference (hd j) (hgd j)).trans (by norm_num)
  have hR : ‖r-reflectedDifference j‖ ≤ (2/10^12 : ℝ) := by
    dsimp only [r, reflectedDifference]
    rw [← star_sub, norm_star]
    exact (disk_difference (hr j) (hgr j)).trans (by norm_num)
  have hχ := disk_product (chi_disk j) hR (chi_norm j) (reflected_difference_norm j)
  have hz : ‖p + chi (anchor j) * r - zetaModel j‖ ≤ (45/10^13 : ℝ) := by
    have h := norm_add_le (p-directDifference j) (chi (anchor j)*r-chiCenter j*reflectedDifference j)
    rw [show (p-directDifference j) + (chi (anchor j)*r-chiCenter j*reflectedDifference j) =
      p + chi (anchor j)*r - zetaModel j by unfold zetaModel; ring] at h
    linarith
  have hL := disk_product (euler_disk j) hz (euler_norm j) (zeta_model_norm j)
  have hAnchor : ‖principalThree (anchor j) - principalCenter j‖ ≤ (1/10^11 : ℝ) := by
    rw [anchor_contours]
    change ‖eulerThree (anchor j) * (p + chi (anchor j)*r) - principalCenter j‖ ≤ _
    have h := norm_add_le (eulerThree (anchor j) * (p + chi (anchor j)*r) - eulerCenter j*zetaModel j)
      (eulerCenter j*zetaModel j - principalCenter j)
    rw [sub_add_sub_cancel] at h
    linarith [principal_model_close j]
  have h₁ := norm_add_le (principalThree (samplePoint j) - principalThree (anchor j))
    (principalThree (anchor j) - principalCenter j)
  rw [sub_add_sub_cancel] at h₁
  have h₂ := norm_add_le (principalThree (samplePoint j) - principalCenter j)
    (principalCenter j - recordedSampleCenter j)
  rw [sub_add_sub_cancel] at h₂
  linarith [anchor_value_error j, principal_center_close j]

theorem panel_of_shared_disks (hd : DirectSumDisks) (hr : ReflectedSumDisks)
    (hgd : DirectContourDisks) (hgr : ReflectedContourDisks) {s : ℂ} (hs : inPanel s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) :=
  firstPanel_reciprocal_of_recorded_disks hs (all_sample_disks hd hr hgd hgr)

#print axioms panel_of_shared_disks

end FVLT.PhaseAwarePanels.FirstPanel.PanelBatch
