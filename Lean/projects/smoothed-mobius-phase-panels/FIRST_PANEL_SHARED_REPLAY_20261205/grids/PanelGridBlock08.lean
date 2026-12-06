import PanelGridMomentTactic

set_option linter.defProp false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex Enclosure
private def near := gridMomentBlockNear% 768 800


def blockCenter8_0 : ℂ := ⟨(-1238203623235328028936013 : ℝ)/10^26, (800702402141708477131390 : ℝ)/10^26⟩

theorem blockDisk8_0 :
    ‖gridMomentRange momentCenter.im momentCenter.re 0 768 800 - blockCenter8_0‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 0 768 800).re -
      (-1238203623235328028936013 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 0 768 800).im -
      (800702402141708477131390 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter8_1 : ℂ := ⟨(-298599699108242645 : ℝ)/10^26, (-97419130871668995 : ℝ)/10^26⟩

theorem blockDisk8_1 :
    ‖gridMomentRange momentCenter.im momentCenter.re 1 768 800 - blockCenter8_1‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 1 768 800).re -
      (-298599699108242645 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 1 768 800).im -
      (-97419130871668995 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter8_2 : ℂ := ⟨(-37870587490 : ℝ)/10^26, (-88481021120 : ℝ)/10^26⟩

theorem blockDisk8_2 :
    ‖gridMomentRange momentCenter.im momentCenter.re 2 768 800 - blockCenter8_2‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 2 768 800).re -
      (-37870587490 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 2 768 800).im -
      (-88481021120 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter8_3 : ℂ := ⟨(14123 : ℝ)/10^26, (-31091 : ℝ)/10^26⟩

theorem blockDisk8_3 :
    ‖gridMomentRange momentCenter.im momentCenter.re 3 768 800 - blockCenter8_3‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 3 768 800).re -
      (14123 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 3 768 800).im -
      (-31091 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter8_4 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk8_4 :
    ‖gridMomentRange momentCenter.im momentCenter.re 4 768 800 - blockCenter8_4‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.2
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 4 768 800).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 4 768 800).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
