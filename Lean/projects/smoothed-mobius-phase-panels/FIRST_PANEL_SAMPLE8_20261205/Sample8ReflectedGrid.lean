import Sample8GridOuter

/-! Grid certificate for the reflected contour. Block centers are rational. -/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.Sample8.Grid.reflected

open Complex Enclosure Sample8Contour Sample8Endpoint

private def center0 : ℂ := ⟨-246038357179 / 10^18, 584183511089 / 10^18⟩

private theorem block0 :
    ‖gridRange (3114992029928805810036510772285005079898567160 / 10^48) 512 640 - center0‖ ≤ (2 / 10^14 : ℝ) := by
  have h := sample8GridBlockNear% 1 512 640
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 512 640).re - (-246038357179 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 512 640).im - (584183511089 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center1 : ℂ := ⟨8337483012209823119 / 10^18, -10658040665161466465 / 10^18⟩

private theorem block1 :
    ‖gridRange (3114992029928805810036510772285005079898567160 / 10^48) 640 768 - center1‖ ≤ (2 / 10^14 : ℝ) := by
  have h := sample8GridBlockNear% 1 640 768
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 640 768).re - (8337483012209823119 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 640 768).im - (-10658040665161466465 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center2 : ℂ := ⟨8448564303906488725 / 10^18, -10487633267301615728 / 10^18⟩

private theorem block2 :
    ‖gridRange (3114992029928805810036510772285005079898567160 / 10^48) 768 896 - center2‖ ≤ (2 / 10^14 : ℝ) := by
  have h := sample8GridBlockNear% 1 768 896
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 768 896).re - (8448564303906488725 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 768 896).im - (-10487633267301615728 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def center3 : ℂ := ⟨-360197171160 / 10^18, 512130777580 / 10^18⟩

private theorem block3 :
    ‖gridRange (3114992029928805810036510772285005079898567160 / 10^48) 896 1024 - center3‖ ≤ (2 / 10^14 : ℝ) := by
  have h := sample8GridBlockNear% 1 896 1024
  have ⟨hr₁, hr₂⟩ := abs_le.mp h.re_isNear
  have ⟨hi₁, hi₂⟩ := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr₁ hr₂ hi₁ hi₂
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 896 1024).re - (-360197171160 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  have hI : |(gridRange (3114992029928805810036510772285005079898567160 / 10^48) 896 1024).im - (512130777580 / 10^18)| ≤ (1 / 10^14 : ℝ) := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  exact (add_le_add hR hI).trans (by norm_num)

private def rawCenter : ℂ := (center0 + center1) + (center2 + center3)

private theorem central_range_disk :
    ‖gridRange (3114992029928805810036510772285005079898567160 / 10^48) 512 1024 - rawCenter‖ ≤ (8 / 10^14 : ℝ) := by
  have hL := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 640)
    (by norm_num : (640 : ℕ) ≤ 768) block0 block1
  have hR := gridRange_join_disk (by norm_num : (768 : ℕ) ≤ 896)
    (by norm_num : (896 : ℕ) ≤ 1024) block2 block3
  have h := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 768)
    (by norm_num : (768 : ℕ) ≤ 1024) hL hR
  exact h.trans (by norm_num)

private theorem full_range_disk :
    ‖gridRange reflectedSample.re 0 1537 - rawCenter‖ ≤ (1 / 10^12 : ℝ) := by
  have hL : ‖gridRange reflectedSample.re 0 512 - 0‖ ≤ (512 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound (s := reflectedSample) rfl (by norm_num [reflectedSample])
      (a := 0) (b := 512) (by norm_num) (fun i hi => Or.inl (Finset.mem_Ico.mp hi).2.le)
    simpa [div_eq_mul_inv] using h
  have hR : ‖gridRange reflectedSample.re 1024 1537 - 0‖ ≤ (513 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound (s := reflectedSample) rfl (by norm_num [reflectedSample])
      (a := 1024) (b := 1537) (by norm_num) (fun i hi => Or.inr (Finset.mem_Ico.mp hi).1)
    simpa [div_eq_mul_inv] using h
  have hσ : reflectedSample.re = 3114992029928805810036510772285005079898567160 / 10^48 := by
    norm_num [reflectedSample]
  have hC : ‖gridRange reflectedSample.re 512 1024 - rawCenter‖ ≤ (8 / 10^14 : ℝ) := by
    rw [hσ]
    exact central_range_disk
  have hCR := gridRange_join_disk (by norm_num : (512 : ℕ) ≤ 1024)
    (by norm_num : (1024 : ℕ) ≤ 1537) hC hR
  have h := gridRange_join_disk (by norm_num : (0 : ℕ) ≤ 512)
    (by norm_num : (512 : ℕ) ≤ 1537) hL hCR
  simp only [add_zero, zero_add] at h
  exact h.trans (by norm_num)

def reflectedGridCenter : ℂ := ⟨296341558953356071 / 10^18, -34059579111468828 / 10^18⟩

def sample8ReflectedGridDisk : Prop :=
  ‖contourGrid reflectedSample - reflectedGridCenter‖ ≤ (3 / 10^14 : ℝ)

theorem certifiedGridDisk : sample8ReflectedGridDisk := by
  have h := contourGrid_of_range_disk (s := reflectedSample) rfl
    (by norm_num [reflectedSample]) (by norm_num [reflectedSample]) full_range_disk
  have hC : ‖(1 + I) * ((1 / 128 : ℝ) • rawCenter) - reflectedGridCenter‖ ≤ (1 / 10^15 : ℝ) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [reflectedGridCenter, rawCenter, center0, center1, center2, center3, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.smul_re, Complex.smul_im]
  unfold sample8ReflectedGridDisk
  rw [show contourGrid reflectedSample - reflectedGridCenter =
    (contourGrid reflectedSample - (1 + I) * ((1 / 128 : ℝ) • rawCenter)) +
      ((1 + I) * ((1 / 128 : ℝ) • rawCenter) - reflectedGridCenter) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h hC).trans (by norm_num))

end FVLT.PhaseAwarePanels.FirstPanel.Sample8.Grid.reflected
