import NextPanelComplexFactors
import NextPanelRecordedBudget

/-! Compose the verified Riemann–Siegel inputs at all indexed anchors. -/

open scoped Real

noncomputable section

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open Complex Zeta.RiemannSiegel
open FirstSample (eulerThree rsSum rsMain rsTail)

def crossing : ℝ := 1382017 / 2

def DirectSumDisks : Prop :=
  ∀ j, ‖rsSum (anchor j) 691008 - directSumCenter j‖ ≤ (1/10^6 : ℝ)

def ReflectedSumDisks : Prop :=
  ∀ j, ‖rsSum (reflectedAnchor j) 691008 - reflectedSumCenter j‖ ≤ (1/10^6 : ℝ)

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

private theorem reflected_difference_norm (j : Fin 36) : ‖reflectedDifference j‖ ≤ 13000 := by
  rw [reflectedDifference, norm_star]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [reflectedSumCenter, reflectedSumNumerators, reflectedGridCenter,
    reflectedGridNumerators, rationalCenter, Complex.sub_re, Complex.sub_im]

private theorem zeta_model_norm (j : Fin 36) : ‖zetaModel j‖ ≤ 2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [zetaModel, directDifference, reflectedDifference, directSumCenter,
    reflectedSumCenter, directGridCenter, reflectedGridCenter, chiCenter, rationalCenter,
    directSumNumerators, reflectedSumNumerators, directGridNumerators, reflectedGridNumerators,
    chiNumerators, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private theorem principal_model_close (j : Fin 36) :
    ‖eulerCenter j * zetaModel j - principalCenter j‖ ≤ (2/10^9 : ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases j <;> norm_num [zetaModel, directDifference, reflectedDifference, directSumCenter,
    reflectedSumCenter, directGridCenter, reflectedGridCenter, chiCenter, eulerCenter,
    principalCenter, rationalCenter, directSumNumerators, reflectedSumNumerators,
    directGridNumerators, reflectedGridNumerators, chiNumerators, eulerNumerators,
    principalNumerators, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private def recordedNumerators : Array (ℤ × ℤ) := #[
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
    ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ) := by
  let p := rsSum (anchor j) 691008 - contourIntegral (anchor j) crossing
  let r := star (rsSum (reflectedAnchor j) 691008 - contourIntegral (reflectedAnchor j) crossing)
  have hp : ‖p-directDifference j‖ ≤ (10001/10^10 : ℝ) :=
    (disk_difference (hd j) (hgd j)).trans (by norm_num)
  have hR : ‖r-reflectedDifference j‖ ≤ (10001/10^10 : ℝ) := by
    dsimp only [r, reflectedDifference]
    rw [← star_sub, norm_star]
    exact (disk_difference (hr j) (hgr j)).trans (by norm_num)
  have hχ := disk_product (chi_disk j) hR (chi_norm j) (reflected_difference_norm j)
  have hz : ‖p + chi (anchor j) * r - zetaModel j‖ ≤ (21/10^7 : ℝ) := by
    have h := norm_add_le (p-directDifference j) (chi (anchor j)*r-chiCenter j*reflectedDifference j)
    rw [show (p-directDifference j) + (chi (anchor j)*r-chiCenter j*reflectedDifference j) =
      p + chi (anchor j)*r - zetaModel j by unfold zetaModel; ring] at h
    linarith
  have hL := disk_product (euler_disk j) hz (euler_norm j) (zeta_model_norm j)
  have hAnchor : ‖principalThree (anchor j) - principalCenter j‖ ≤ (49/10^7 : ℝ) := by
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

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
