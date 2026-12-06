import PanelGridMomentTactic

set_option linter.defProp false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
open Complex Enclosure
private def near := gridMomentBlockNear% 896 928


def blockCenter12_0 : ℂ := ⟨(67971894924263949 : ℝ)/10^26, (-39317982573099477 : ℝ)/10^26⟩

theorem blockDisk12_0 :
    ‖gridMomentRange momentCenter.im momentCenter.re 0 896 928 - blockCenter12_0‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 0 896 928).re -
      (67971894924263949 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 0 896 928).im -
      (-39317982573099477 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter12_1 : ℂ := ⟨(159671015814 : ℝ)/10^26, (43200130961 : ℝ)/10^26⟩

theorem blockDisk12_1 :
    ‖gridMomentRange momentCenter.im momentCenter.re 1 896 928 - blockCenter12_1‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 1 896 928).re -
      (159671015814 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 1 896 928).im -
      (43200130961 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter12_2 : ℂ := ⟨(172615 : ℝ)/10^26, (303064 : ℝ)/10^26⟩

theorem blockDisk12_2 :
    ‖gridMomentRange momentCenter.im momentCenter.re 2 896 928 - blockCenter12_2‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 2 896 928).re -
      (172615 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 2 896 928).im -
      (303064 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter12_3 : ℂ := ⟨(0 : ℝ)/10^26, (1 : ℝ)/10^26⟩

theorem blockDisk12_3 :
    ‖gridMomentRange momentCenter.im momentCenter.re 3 896 928 - blockCenter12_3‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.1
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 3 896 928).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 3 896 928).im -
      (1 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

def blockCenter12_4 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem blockDisk12_4 :
    ‖gridMomentRange momentCenter.im momentCenter.re 4 896 928 - blockCenter12_4‖ ≤
      (1 / 10^24 : ℝ) := by
  have h := near.2.2.2.2
  have hr := abs_le.mp h.re_isNear
  have hi := abs_le.mp h.im_isNear
  norm_num [Enclosure.sfrac] at hr hi
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  have hR : |(gridMomentRange momentCenter.im momentCenter.re 4 896 928).re -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hr.1, hr.2]
  have hI : |(gridMomentRange momentCenter.im momentCenter.re 4 896 928).im -
      (0 : ℝ)/10^26| ≤ (1 / (2*10^24) : ℝ) := by
    rw [abs_le]
    norm_num [momentCenter, Enclosure.sfrac]
    constructor <;> linarith [hi.1, hi.2]
  exact (add_le_add hR hI).trans (by norm_num)

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
