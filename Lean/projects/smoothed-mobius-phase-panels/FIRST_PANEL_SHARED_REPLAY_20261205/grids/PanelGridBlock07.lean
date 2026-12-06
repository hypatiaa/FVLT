import PanelGridMomentTactic

set_option linter.defProp false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex Enclosure
private def near := gridMomentBlockNear% 736 768


def blockCenter7_0 : ℂ := ⟨(-1233452908860181728654381 : ℝ)/10^26, (813798504660531037968210 : ℝ)/10^26⟩

theorem blockDisk7_0 :
    ‖gridMomentRange momentCenter.im momentCenter.re 0 736 768 - blockCenter7_0‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 0 736 768).re -
      (-1233452908860181728654381 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 0 736 768).im -
      (813798504660531037968210 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter7_1 : ℂ := ⟨(323549010477895065 : ℝ)/10^26, (98255489877126713 : ℝ)/10^26⟩

theorem blockDisk7_1 :
    ‖gridMomentRange momentCenter.im momentCenter.re 1 736 768 - blockCenter7_1‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 1 736 768).re -
      (323549010477895065 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 1 736 768).im -
      (98255489877126713 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter7_2 : ℂ := ⟨(-44207987136 : ℝ)/10^26, (-97166469778 : ℝ)/10^26⟩

theorem blockDisk7_2 :
    ‖gridMomentRange momentCenter.im momentCenter.re 2 736 768 - blockCenter7_2‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 2 736 768).re -
      (-44207987136 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 2 736 768).im -
      (-97166469778 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter7_3 : ℂ := ⟨(-15297 : ℝ)/10^26, (35896 : ℝ)/10^26⟩

theorem blockDisk7_3 :
    ‖gridMomentRange momentCenter.im momentCenter.re 3 736 768 - blockCenter7_3‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 3 736 768).re -
      (-15297 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 3 736 768).im -
      (35896 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter7_4 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk7_4 :
    ‖gridMomentRange momentCenter.im momentCenter.re 4 736 768 - blockCenter7_4‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.2
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 4 736 768).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 4 736 768).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
