import FirstPanelRecordedBudget
import Sample8Anchor

/-! The concrete panel certificate with sample 0 and sample 8 supplied as separate inputs. -/

namespace FVLT.PhaseAwarePanels.FirstPanel

private theorem recorded_zero_disk (h : firstSampleBox) :
    ‖principalThree (samplePoint 0) - recordedSampleCenter 0‖ ≤ (1 / 10^10 : ℝ) := by
  obtain ⟨hrl, hru, hil, hiu⟩ := h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, recordedSampleCenter_zero]
  have hre : |(principalThree (samplePoint 0)).re - ((14741004337 : ℝ) / (2*10^10))| ≤ 1/(2*10^10) := by
    rw [abs_le]
    constructor <;> linarith
  have him : |(principalThree (samplePoint 0)).im - ((1082729565 : ℝ) / (2*10^10))| ≤ 1/(2*10^10) := by
    rw [abs_le]
    constructor <;> linarith
  exact (add_le_add hre him).trans_eq (by ring)

private theorem recorded_eight_disk (h : Sample8.actualBox) :
    ‖principalThree (samplePoint 8) - recordedSampleCenter 8‖ ≤ (1 / 10^10 : ℝ) := by
  obtain ⟨hrl, hru, hil, hiu⟩ := h
  simp only [Sample8.actual] at hrl hru hil hiu
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im, recordedSampleCenter_eight]
  have hre : |(principalThree (samplePoint 8)).re - ((14154949885 : ℝ) / (2*10^10))| ≤ 1/(2*10^10) := by
    rw [abs_le]
    constructor <;> linarith
  have him : |(principalThree (samplePoint 8)).im - ((1517356927 : ℝ) / (2*10^10))| ≤ 1/(2*10^10) := by
    rw [abs_le]
    constructor <;> linarith
  exact (add_le_add hre him).trans_eq (by ring)

theorem firstPanel_reciprocal_of_other_disks {s : ℂ} (hs : inPanel s)
    (h0 : firstSampleBox) (h8 : Sample8.actualBox)
    (h : ∀ j : Fin 36, j ≠ 0 → j ≠ 8 →
      ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (1 / 10^10 : ℝ)) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (10000 / 5879 : ℝ) := by
  apply firstPanel_reciprocal_of_recorded_disks hs
  intro j
  by_cases hj : j = 0
  · subst j
    exact recorded_zero_disk h0
  by_cases hk : j = 8
  · subst j
    exact recorded_eight_disk h8
  exact h j hj hk

#print axioms firstPanel_reciprocal_of_other_disks

end FVLT.PhaseAwarePanels.FirstPanel
