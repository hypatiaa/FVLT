import PanelMomentEvaluation
import PanelMomentPhase

/-! Propagate the checked shared moments to the complete 72 short sums. -/

open scoped BigOperators Real

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.PanelBatch

open Complex
open FirstSample (rsSum)
open SharedShorts (scaledMoment scaledLog ordinate logN)

private theorem ordinate_eq (r : Bool) : ordinate r = phaseCenter r := by
  cases r <;> apply Complex.ext <;>
    norm_num [ordinate, SharedShorts.sigma, SharedShorts.height, Enclosure.sfrac,
      phaseCenter, center, height, Complex.sub_re, Complex.sub_im]

private theorem reverse_scale (r : Bool) (j : Fin 36) (n : ℕ) :
    (scaledLog n : ℂ) * momentOffset r j =
    (-(Real.log n : ℂ)) * (phaseAnchor r j - phaseCenter r) := by
  unfold scaledLog logN momentOffset
  norm_num [Enclosure.sfrac]
  ring

private theorem shared_model_eq (r : Bool) (j : Fin 36) :
    (∑ k : Fin 46, scaledMoment r k.val * momentOffset r j ^ k.val) =
      shortSumMomentPoly (phaseCenter r) (phaseAnchor r j - phaseCenter r) := by
  unfold shortSumMomentPoly
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [scaledMoment, shortSumMoment, ordinate_eq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [Complex.ofReal_pow, Complex.ofReal_natCast]
  have hh := congrArg (fun a : ℂ => a^k.val) (reverse_scale r j n)
  rw [mul_pow, mul_pow] at hh
  calc
    _ = (n : ℂ)^(-phaseCenter r) *
        ((scaledLog n : ℂ)^k.val * momentOffset r j^k.val) / k.val.factorial := by ring
    _ = _ := by rw [hh]; ring

theorem complete_sum_disk
    (hMoments : ∀ (r : Bool) (k : Fin 46), ‖scaledMoment r k.val - momentCenter r k‖ ≤ (1/10^17 : ℝ))
    (r : Bool) (j : Fin 36) :
    ‖rsSum (phaseAnchor r j) 691008 - expectedSumCenter r j‖ ≤ (1/10^12 : ℝ) := by
  have ht := shared_short_sum_error (phase_center_re r) (phase_anchor_radius r j)
  rw [show phaseCenter r + (phaseAnchor r j - phaseCenter r) = phaseAnchor r j by ring,
    ← shared_model_eq] at ht
  have heval : ‖(∑ k : Fin 46, scaledMoment r k.val * momentOffset r j ^ k.val) - momentModel r j‖ ≤
      (46/10^17 : ℝ) := by
    unfold momentModel
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k : Fin 46, (1/10^17 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← sub_mul, norm_mul, norm_pow]
        exact (mul_le_mul (hMoments r k) (pow_le_one₀ (norm_nonneg _) (moment_offset_norm r j))
          (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (by ring)
      _ = _ := by norm_num
  have hm := moment_model_disk r j
  let z := ∑ k : Fin 46, scaledMoment r k.val * momentOffset r j ^ k.val
  have h := norm_add_le (rsSum (phaseAnchor r j) 691008-z) (z-momentModel r j)
  rw [sub_add_sub_cancel] at h
  have h' := norm_add_le (rsSum (phaseAnchor r j) 691008-momentModel r j)
    (momentModel r j-expectedSumCenter r j)
  rw [sub_add_sub_cancel] at h'
  change ‖rsSum (phaseAnchor r j) 691008-z‖ ≤ _ at ht
  change ‖z-momentModel r j‖ ≤ _ at heval
  linarith

#print axioms complete_sum_disk

end FVLT.PhaseAwarePanels.FirstPanel.PanelBatch
