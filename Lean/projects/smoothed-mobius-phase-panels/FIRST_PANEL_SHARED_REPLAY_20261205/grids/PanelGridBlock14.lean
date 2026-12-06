import PanelGridMomentTactic

set_option linter.defProp false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex Enclosure
private def near := gridMomentBlockNear% 960 992


def blockCenter14_0 : ℂ := ⟨(819071939 : ℝ)/10^26, (1509725150 : ℝ)/10^26⟩

theorem blockDisk14_0 :
    ‖gridMomentRange momentCenter.im momentCenter.re 0 960 992 - blockCenter14_0‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 0 960 992).re -
      (819071939 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 0 960 992).im -
      (1509725150 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter14_1 : ℂ := ⟨(-1525 : ℝ)/10^26, (5121 : ℝ)/10^26⟩

theorem blockDisk14_1 :
    ‖gridMomentRange momentCenter.im momentCenter.re 1 960 992 - blockCenter14_1‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 1 960 992).re -
      (-1525 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 1 960 992).im -
      (5121 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter14_2 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk14_2 :
    ‖gridMomentRange momentCenter.im momentCenter.re 2 960 992 - blockCenter14_2‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 2 960 992).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 2 960 992).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter14_3 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk14_3 :
    ‖gridMomentRange momentCenter.im momentCenter.re 3 960 992 - blockCenter14_3‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 3 960 992).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 3 960 992).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter14_4 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk14_4 :
    ‖gridMomentRange momentCenter.im momentCenter.re 4 960 992 - blockCenter14_4‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.2
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 4 960 992).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 4 960 992).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
