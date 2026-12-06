import Sample8Anchor
import Sample8Euler
import Sample8Endpoint
import Sample8ChiNumeric

/-! Error propagation from paired numerical disks to the exact sample-8 box. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8

open Complex Zeta.RiemannSiegel
open Sample8Contour Sample8Endpoint
open FirstSample (eulerThree rsSum rsMain rsTail)

/-- Rational centers for final error propagation. -/
def directCenter : ℂ := ⟨538870319028965624 / 10^18, 159755942984303952 / 10^18⟩
def reflectedCenter : ℂ := ⟨-399442115020845413673 / 10^18, 178618321593329026018 / 10^18⟩
def directGridCenter : ℂ := ⟨466325392314 / 10^18, -53596417684 / 10^18⟩
def reflectedGridCenter : ℂ := ⟨296341558953356071 / 10^18, -34059579111468828 / 10^18⟩
private def eulerCenter : ℂ := ⟨1.245699366987976, -0.226949383148951⟩
private def principalCenter : ℂ := ⟨0.7077474942983633, 0.0758678463431738⟩

def directSumDisk : Prop := ‖rsSum anchor 691008 - directCenter‖ ≤ (1 / 10^13 : ℝ)
def reflectedSumDisk : Prop :=
  ‖rsSum reflectedSample 691008 - reflectedCenter‖ ≤ (1 / 10^13 : ℝ)

private theorem direct_eq : directSample = anchor := rfl

private theorem reflected_eq : (starRingEnd ℂ) (1 - anchor) = reflectedSample := by
  apply Complex.ext <;> simp [anchor, reflectedSample, sampleHeight, Complex.sub_im]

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

private theorem euler_center_disk : ‖eulerThree anchor - eulerCenter‖ ≤ (2 / 10^15 : ℝ) := by
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := euler_anchor_box
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, eulerCenter]
  have hR : |(eulerThree anchor).re - 1.245699366987976| ≤ (1 / 10^15 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  have hI : |(eulerThree anchor).im - (-0.226949383148951)| ≤ (1 / 10^15 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

private theorem euler_norm : ‖eulerThree anchor‖ ≤ 2 := by
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := euler_anchor_box
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  linarith

private theorem chi_norm : ‖chi anchor‖ ≤ (1 / 10^5 : ℝ) := by
  have hc : ‖chiCenter‖ ≤ (2 / 10^6 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [chiCenter]
  have h := (norm_sub_norm_le (chi anchor) chiCenter).trans chi_anchor_disk
  linarith

private theorem principal_of_contours :
    principalThree anchor = eulerThree anchor *
      ((rsSum anchor 691008 - contourIntegral directSample crossing) +
        chi anchor * star (rsSum reflectedSample 691008 -
          contourIntegral reflectedSample crossing)) := by
  rw [anchor_rs, rsMain, rsTail, mirrorContourIntegral, reflected_eq, direct_eq]
  rw [show ((691008 : ℕ) : ℝ) + 1 / 2 = crossing by norm_num [crossing]]
  rw [star_sub]
  change _ = eulerThree anchor * (_ + chi anchor *
    ((starRingEnd ℂ) (rsSum reflectedSample 691008) -
      (starRingEnd ℂ) (contourIntegral reflectedSample crossing)))
  ring

/-- The four finite disks at the rational anchor suffice for the original box. -/
theorem actualBox_of_four_disks (hd : directSumDisk) (hr : reflectedSumDisk)
    (hgd : ‖contourGrid directSample - directGridCenter‖ ≤ (3 / 10^14 : ℝ))
    (hgr : ‖contourGrid reflectedSample - reflectedGridCenter‖ ≤ (3 / 10^14 : ℝ)) :
    actualBox := by
  apply actualBox_of_anchorBox
  let p := rsSum anchor 691008 - contourIntegral directSample crossing
  let r := star (rsSum reflectedSample 691008 - contourIntegral reflectedSample crossing)
  let a := directCenter - directGridCenter
  let b := star (reflectedCenter - reflectedGridCenter)
  let z := a + chiCenter * b
  have ta := sample8_both_contour_grid_errors
  have gd : ‖contourIntegral directSample crossing - directGridCenter‖ ≤ (4 / 10^14 : ℝ) := by
    have h := norm_sub_le (contourIntegral directSample crossing - contourGrid directSample)
      (directGridCenter - contourGrid directSample)
    rw [norm_sub_rev directGridCenter] at h
    have he : contourIntegral directSample crossing - contourGrid directSample -
        (directGridCenter - contourGrid directSample) =
        contourIntegral directSample crossing - directGridCenter := by ring
    rw [he] at h
    linarith [ta.1.le]
  have gr : ‖contourIntegral reflectedSample crossing - reflectedGridCenter‖ ≤ (4 / 10^14 : ℝ) := by
    have h := norm_sub_le (contourIntegral reflectedSample crossing - contourGrid reflectedSample)
      (reflectedGridCenter - contourGrid reflectedSample)
    rw [norm_sub_rev reflectedGridCenter] at h
    have he : contourIntegral reflectedSample crossing - contourGrid reflectedSample -
        (reflectedGridCenter - contourGrid reflectedSample) =
        contourIntegral reflectedSample crossing - reflectedGridCenter := by ring
    rw [he] at h
    linarith [ta.2.le]
  have hp : ‖p-a‖ ≤ (14 / 10^14 : ℝ) :=
    (disk_difference hd gd).trans (by norm_num)
  have hR : ‖r-b‖ ≤ (14 / 10^14 : ℝ) := by
    dsimp only [r, b]
    rw [← star_sub, norm_star]
    exact (disk_difference hr gr).trans (by norm_num)
  have hb : ‖b‖ ≤ 600 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [b, reflectedCenter, reflectedGridCenter, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.sub_re, Complex.sub_im]
  have hz : ‖z‖ ≤ 1 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [z, a, b, directCenter, reflectedCenter, directGridCenter, reflectedGridCenter,
      chiCenter, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hc : ‖eulerCenter * z - principalCenter‖ ≤ (1 / 10^15 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [z, a, b, directCenter, reflectedCenter, directGridCenter, reflectedGridCenter,
      eulerCenter, principalCenter, chiCenter, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
  have hZ : ‖p + chi anchor * r - z‖ ≤ (15 / 10^14 : ℝ) := by
    have hχ := disk_product chi_anchor_disk hR chi_norm hb
    have h := norm_add_le (p-a) (chi anchor * r - chiCenter * b)
    rw [show (p-a) + (chi anchor * r - chiCenter * b) = p + chi anchor * r - z by
      dsimp [z]; ring] at h
    linarith
  have hf := disk_product euler_center_disk hZ euler_norm hz
  have h : ‖principalThree anchor - principalCenter‖ ≤ (4 / 10^13 : ℝ) := by
    have h' := norm_add_le (eulerThree anchor * (p + chi anchor * r) - eulerCenter*z)
      (eulerCenter*z - principalCenter)
    rw [sub_add_sub_cancel] at h'
    rw [principal_of_contours]
    change ‖eulerThree anchor * (p + chi anchor * r) - principalCenter‖ ≤ _
    linarith
  have hRe := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
  have hIm := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  simp only [Complex.sub_re, Complex.sub_im, principalCenter] at hRe hIm
  exact ⟨by linarith [hRe.1], by linarith [hRe.2], by linarith [hIm.1], by linarith [hIm.2]⟩

end FVLT.PhaseAwarePanels.FirstPanel.Sample8
