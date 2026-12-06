import PanelGridBlock00
import PanelGridBlock01
import PanelGridBlock02
import PanelGridBlock03
import PanelGridBlock04
import PanelGridBlock05
import PanelGridBlock06
import PanelGridBlock07
import PanelGridBlock08
import PanelGridBlock09
import PanelGridBlock10
import PanelGridBlock11
import PanelGridBlock12
import PanelGridBlock13
import PanelGridBlock14
import PanelGridBlock15

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open Complex

def momentApprox0 : ℂ := ⟨(-3025370504860442880814819 : ℝ)/10^26, (1522278329978170264111180 : ℝ)/10^26⟩

theorem momentDisk0 : ‖gridMoment momentCenter 0 - momentApprox0‖ ≤ (16 / 10^24 : ℝ) := by
  have join0_2 := gridMomentRange_join (by decide) (by decide) blockDisk0_0 blockDisk1_0
  have join2_4 := gridMomentRange_join (by decide) (by decide) blockDisk2_0 blockDisk3_0
  have join0_4 := gridMomentRange_join (by decide) (by decide) join0_2 join2_4
  have join4_6 := gridMomentRange_join (by decide) (by decide) blockDisk4_0 blockDisk5_0
  have join6_8 := gridMomentRange_join (by decide) (by decide) blockDisk6_0 blockDisk7_0
  have join4_8 := gridMomentRange_join (by decide) (by decide) join4_6 join6_8
  have join0_8 := gridMomentRange_join (by decide) (by decide) join0_4 join4_8
  have join8_10 := gridMomentRange_join (by decide) (by decide) blockDisk8_0 blockDisk9_0
  have join10_12 := gridMomentRange_join (by decide) (by decide) blockDisk10_0 blockDisk11_0
  have join8_12 := gridMomentRange_join (by decide) (by decide) join8_10 join10_12
  have join12_14 := gridMomentRange_join (by decide) (by decide) blockDisk12_0 blockDisk13_0
  have join14_16 := gridMomentRange_join (by decide) (by decide) blockDisk14_0 blockDisk15_0
  have join12_16 := gridMomentRange_join (by decide) (by decide) join12_14 join14_16
  have join8_16 := gridMomentRange_join (by decide) (by decide) join8_12 join12_16
  have join0_16 := gridMomentRange_join (by decide) (by decide) join0_8 join8_16
  have he : ((((blockCenter0_0 + blockCenter1_0) + (blockCenter2_0 + blockCenter3_0)) + ((blockCenter4_0 + blockCenter5_0) + (blockCenter6_0 + blockCenter7_0))) + (((blockCenter8_0 + blockCenter9_0) + (blockCenter10_0 + blockCenter11_0)) + ((blockCenter12_0 + blockCenter13_0) + (blockCenter14_0 + blockCenter15_0)))) = momentApprox0 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, blockCenter0_0, blockCenter1_0, blockCenter2_0, blockCenter3_0, blockCenter4_0, blockCenter5_0, blockCenter6_0, blockCenter7_0, blockCenter8_0, blockCenter9_0, blockCenter10_0, blockCenter11_0, blockCenter12_0, blockCenter13_0, blockCenter14_0, blockCenter15_0, momentApprox0]
  rw [he] at join0_16
  unfold gridMoment
  exact join0_16.trans (by norm_num)

def momentApprox1 : ℂ := ⟨(34731289639954285 : ℝ)/10^26, (-568970050513190 : ℝ)/10^26⟩

theorem momentDisk1 : ‖gridMoment momentCenter 1 - momentApprox1‖ ≤ (16 / 10^24 : ℝ) := by
  have join0_2 := gridMomentRange_join (by decide) (by decide) blockDisk0_1 blockDisk1_1
  have join2_4 := gridMomentRange_join (by decide) (by decide) blockDisk2_1 blockDisk3_1
  have join0_4 := gridMomentRange_join (by decide) (by decide) join0_2 join2_4
  have join4_6 := gridMomentRange_join (by decide) (by decide) blockDisk4_1 blockDisk5_1
  have join6_8 := gridMomentRange_join (by decide) (by decide) blockDisk6_1 blockDisk7_1
  have join4_8 := gridMomentRange_join (by decide) (by decide) join4_6 join6_8
  have join0_8 := gridMomentRange_join (by decide) (by decide) join0_4 join4_8
  have join8_10 := gridMomentRange_join (by decide) (by decide) blockDisk8_1 blockDisk9_1
  have join10_12 := gridMomentRange_join (by decide) (by decide) blockDisk10_1 blockDisk11_1
  have join8_12 := gridMomentRange_join (by decide) (by decide) join8_10 join10_12
  have join12_14 := gridMomentRange_join (by decide) (by decide) blockDisk12_1 blockDisk13_1
  have join14_16 := gridMomentRange_join (by decide) (by decide) blockDisk14_1 blockDisk15_1
  have join12_16 := gridMomentRange_join (by decide) (by decide) join12_14 join14_16
  have join8_16 := gridMomentRange_join (by decide) (by decide) join8_12 join12_16
  have join0_16 := gridMomentRange_join (by decide) (by decide) join0_8 join8_16
  have he : ((((blockCenter0_1 + blockCenter1_1) + (blockCenter2_1 + blockCenter3_1)) + ((blockCenter4_1 + blockCenter5_1) + (blockCenter6_1 + blockCenter7_1))) + (((blockCenter8_1 + blockCenter9_1) + (blockCenter10_1 + blockCenter11_1)) + ((blockCenter12_1 + blockCenter13_1) + (blockCenter14_1 + blockCenter15_1)))) = momentApprox1 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, blockCenter0_1, blockCenter1_1, blockCenter2_1, blockCenter3_1, blockCenter4_1, blockCenter5_1, blockCenter6_1, blockCenter7_1, blockCenter8_1, blockCenter9_1, blockCenter10_1, blockCenter11_1, blockCenter12_1, blockCenter13_1, blockCenter14_1, blockCenter15_1, momentApprox1]
  rw [he] at join0_16
  unfold gridMoment
  exact join0_16.trans (by norm_num)

def momentApprox2 : ℂ := ⟨(-7462733923 : ℝ)/10^26, (-434853574024 : ℝ)/10^26⟩

theorem momentDisk2 : ‖gridMoment momentCenter 2 - momentApprox2‖ ≤ (16 / 10^24 : ℝ) := by
  have join0_2 := gridMomentRange_join (by decide) (by decide) blockDisk0_2 blockDisk1_2
  have join2_4 := gridMomentRange_join (by decide) (by decide) blockDisk2_2 blockDisk3_2
  have join0_4 := gridMomentRange_join (by decide) (by decide) join0_2 join2_4
  have join4_6 := gridMomentRange_join (by decide) (by decide) blockDisk4_2 blockDisk5_2
  have join6_8 := gridMomentRange_join (by decide) (by decide) blockDisk6_2 blockDisk7_2
  have join4_8 := gridMomentRange_join (by decide) (by decide) join4_6 join6_8
  have join0_8 := gridMomentRange_join (by decide) (by decide) join0_4 join4_8
  have join8_10 := gridMomentRange_join (by decide) (by decide) blockDisk8_2 blockDisk9_2
  have join10_12 := gridMomentRange_join (by decide) (by decide) blockDisk10_2 blockDisk11_2
  have join8_12 := gridMomentRange_join (by decide) (by decide) join8_10 join10_12
  have join12_14 := gridMomentRange_join (by decide) (by decide) blockDisk12_2 blockDisk13_2
  have join14_16 := gridMomentRange_join (by decide) (by decide) blockDisk14_2 blockDisk15_2
  have join12_16 := gridMomentRange_join (by decide) (by decide) join12_14 join14_16
  have join8_16 := gridMomentRange_join (by decide) (by decide) join8_12 join12_16
  have join0_16 := gridMomentRange_join (by decide) (by decide) join0_8 join8_16
  have he : ((((blockCenter0_2 + blockCenter1_2) + (blockCenter2_2 + blockCenter3_2)) + ((blockCenter4_2 + blockCenter5_2) + (blockCenter6_2 + blockCenter7_2))) + (((blockCenter8_2 + blockCenter9_2) + (blockCenter10_2 + blockCenter11_2)) + ((blockCenter12_2 + blockCenter13_2) + (blockCenter14_2 + blockCenter15_2)))) = momentApprox2 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, blockCenter0_2, blockCenter1_2, blockCenter2_2, blockCenter3_2, blockCenter4_2, blockCenter5_2, blockCenter6_2, blockCenter7_2, blockCenter8_2, blockCenter9_2, blockCenter10_2, blockCenter11_2, blockCenter12_2, blockCenter13_2, blockCenter14_2, blockCenter15_2, momentApprox2]
  rw [he] at join0_16
  unfold gridMoment
  exact join0_16.trans (by norm_num)

def momentApprox3 : ℂ := ⟨(-4522 : ℝ)/10^26, (12674 : ℝ)/10^26⟩

theorem momentDisk3 : ‖gridMoment momentCenter 3 - momentApprox3‖ ≤ (16 / 10^24 : ℝ) := by
  have join0_2 := gridMomentRange_join (by decide) (by decide) blockDisk0_3 blockDisk1_3
  have join2_4 := gridMomentRange_join (by decide) (by decide) blockDisk2_3 blockDisk3_3
  have join0_4 := gridMomentRange_join (by decide) (by decide) join0_2 join2_4
  have join4_6 := gridMomentRange_join (by decide) (by decide) blockDisk4_3 blockDisk5_3
  have join6_8 := gridMomentRange_join (by decide) (by decide) blockDisk6_3 blockDisk7_3
  have join4_8 := gridMomentRange_join (by decide) (by decide) join4_6 join6_8
  have join0_8 := gridMomentRange_join (by decide) (by decide) join0_4 join4_8
  have join8_10 := gridMomentRange_join (by decide) (by decide) blockDisk8_3 blockDisk9_3
  have join10_12 := gridMomentRange_join (by decide) (by decide) blockDisk10_3 blockDisk11_3
  have join8_12 := gridMomentRange_join (by decide) (by decide) join8_10 join10_12
  have join12_14 := gridMomentRange_join (by decide) (by decide) blockDisk12_3 blockDisk13_3
  have join14_16 := gridMomentRange_join (by decide) (by decide) blockDisk14_3 blockDisk15_3
  have join12_16 := gridMomentRange_join (by decide) (by decide) join12_14 join14_16
  have join8_16 := gridMomentRange_join (by decide) (by decide) join8_12 join12_16
  have join0_16 := gridMomentRange_join (by decide) (by decide) join0_8 join8_16
  have he : ((((blockCenter0_3 + blockCenter1_3) + (blockCenter2_3 + blockCenter3_3)) + ((blockCenter4_3 + blockCenter5_3) + (blockCenter6_3 + blockCenter7_3))) + (((blockCenter8_3 + blockCenter9_3) + (blockCenter10_3 + blockCenter11_3)) + ((blockCenter12_3 + blockCenter13_3) + (blockCenter14_3 + blockCenter15_3)))) = momentApprox3 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, blockCenter0_3, blockCenter1_3, blockCenter2_3, blockCenter3_3, blockCenter4_3, blockCenter5_3, blockCenter6_3, blockCenter7_3, blockCenter8_3, blockCenter9_3, blockCenter10_3, blockCenter11_3, blockCenter12_3, blockCenter13_3, blockCenter14_3, blockCenter15_3, momentApprox3]
  rw [he] at join0_16
  unfold gridMoment
  exact join0_16.trans (by norm_num)

def momentApprox4 : ℂ := ⟨(0 : ℝ)/10^26, (0 : ℝ)/10^26⟩

theorem momentDisk4 : ‖gridMoment momentCenter 4 - momentApprox4‖ ≤ (16 / 10^24 : ℝ) := by
  have join0_2 := gridMomentRange_join (by decide) (by decide) blockDisk0_4 blockDisk1_4
  have join2_4 := gridMomentRange_join (by decide) (by decide) blockDisk2_4 blockDisk3_4
  have join0_4 := gridMomentRange_join (by decide) (by decide) join0_2 join2_4
  have join4_6 := gridMomentRange_join (by decide) (by decide) blockDisk4_4 blockDisk5_4
  have join6_8 := gridMomentRange_join (by decide) (by decide) blockDisk6_4 blockDisk7_4
  have join4_8 := gridMomentRange_join (by decide) (by decide) join4_6 join6_8
  have join0_8 := gridMomentRange_join (by decide) (by decide) join0_4 join4_8
  have join8_10 := gridMomentRange_join (by decide) (by decide) blockDisk8_4 blockDisk9_4
  have join10_12 := gridMomentRange_join (by decide) (by decide) blockDisk10_4 blockDisk11_4
  have join8_12 := gridMomentRange_join (by decide) (by decide) join8_10 join10_12
  have join12_14 := gridMomentRange_join (by decide) (by decide) blockDisk12_4 blockDisk13_4
  have join14_16 := gridMomentRange_join (by decide) (by decide) blockDisk14_4 blockDisk15_4
  have join12_16 := gridMomentRange_join (by decide) (by decide) join12_14 join14_16
  have join8_16 := gridMomentRange_join (by decide) (by decide) join8_12 join12_16
  have join0_16 := gridMomentRange_join (by decide) (by decide) join0_8 join8_16
  have he : ((((blockCenter0_4 + blockCenter1_4) + (blockCenter2_4 + blockCenter3_4)) + ((blockCenter4_4 + blockCenter5_4) + (blockCenter6_4 + blockCenter7_4))) + (((blockCenter8_4 + blockCenter9_4) + (blockCenter10_4 + blockCenter11_4)) + ((blockCenter12_4 + blockCenter13_4) + (blockCenter14_4 + blockCenter15_4)))) = momentApprox4 := by
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, blockCenter0_4, blockCenter1_4, blockCenter2_4, blockCenter3_4, blockCenter4_4, blockCenter5_4, blockCenter6_4, blockCenter7_4, blockCenter8_4, blockCenter9_4, blockCenter10_4, blockCenter11_4, blockCenter12_4, blockCenter13_4, blockCenter14_4, blockCenter15_4, momentApprox4]
  rw [he] at join0_16
  unfold gridMoment
  exact join0_16.trans (by norm_num)


def momentApprox (k : ℕ) : ℂ :=
  match k with
  | 0 => momentApprox0
  | 1 => momentApprox1
  | 2 => momentApprox2
  | 3 => momentApprox3
  | 4 => momentApprox4
  | _ => 0

theorem momentDisk {k : ℕ} (hk : k < 5) :
    ‖gridMoment momentCenter k - momentApprox k‖ ≤ (16 / 10^24 : ℝ) := by
  interval_cases k
  · exact momentDisk0
  · exact momentDisk1
  · exact momentDisk2
  · exact momentDisk3
  · exact momentDisk4

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
