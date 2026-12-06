import NextPanelRecordedBudget

/-! Extend the next panel left of its sampling circle with the weighted Taylor tail. -/

open scoped BigOperators Real
open Complex

noncomputable section
namespace FVLT.PhaseAwarePanels.NextPanel

def inWideNextPanel (s : ℂ) : Prop :=
  18/25 ≤ s.re ∧ s.re ≤ 1 ∧ height - 3/2 ≤ s.im ∧ s.im ≤ height - 1

private theorem wide_scaled_norm {s : ℂ} (hs : inWideNextPanel s) :
    ‖scaled s‖ ≤ (63/50 : ℝ) := by
  unfold inWideNextPanel at hs
  have hr : |(s-center).re| ≤ (23/100 : ℝ) := by
    rw [abs_le]
    norm_num [center, Complex.sub_re]
    exact ⟨by linarith [hs.1], by linarith [hs.2.1]⟩
  have hi : |(s-center).im| ≤ (1/4 : ℝ) := by
    rw [abs_le]
    norm_num [center, Complex.sub_im]
    exact ⟨by linarith [hs.2.2.1], by linarith [hs.2.2.2]⟩
  have h2 : ‖s-center‖^2 ≤ (23/100 : ℝ)^2 + (1/4 : ℝ)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linarith [sq_abs (s-center).re, sq_abs (s-center).im,
      pow_le_pow_left₀ (abs_nonneg _) hr 2, pow_le_pow_left₀ (abs_nonneg _) hi 2]
  rw [scaled, norm_mul, show ‖((100/27 : ℝ) : ℂ)‖ = 100/27 by simp]
  nlinarith [norm_nonneg (s-center)]

private theorem wide_remainder {u : ℂ} (hu : ‖u‖ ≤ (63/50 : ℝ)) :
    ‖(∑' j : ℕ, panelCauchyCoeff j * u^j) -
        ∑ k ∈ Finset.range 36, folded panelCauchyCoeff k * u^k‖ ≤ (181/1000 : ℝ) := by
  let R : ℝ := 63/50
  let B : ℝ := (50000000000 : ℝ) * q^36 / (1-q^36)
  have hR : 0 ≤ R := by norm_num [R]
  have hq : 0 ≤ q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hqr : 0 ≤ q*R := mul_nonneg hq hR
  have hqr1 : q*R < 1 := by norm_num [q, R]
  have hpoint (j : ℕ) : ‖panelCauchyCoeff j * u^j‖ ≤ 50000000000 * (q*R)^j := by
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul (panelCauchyCoeff_bound j) (pow_le_pow_left₀ (norm_nonneg _) hu j)
      (pow_nonneg (norm_nonneg _) _) (by positivity)
  have hs : Summable (fun j : ℕ => panelCauchyCoeff j * u^j) :=
    ((hasSum_geometric_of_lt_one hqr hqr1).mul_left (50000000000 : ℝ)).summable.of_norm_bounded hpoint
  have hsplit : (∑ k ∈ Finset.range 36, panelCauchyCoeff k * u^k) +
      taylorTail panelCauchyCoeff 36 u = ∑' j : ℕ, panelCauchyCoeff j * u^j := by
    simpa only [taylorTail, Nat.add_comm 36] using hs.sum_add_tsum_nat_add 36
  have htail : ‖taylorTail panelCauchyCoeff 36 u‖ ≤ 50000000000 * (q*R)^36 / (1-q*R) := by
    apply norm_tsum_le_geometric hqr hqr1
    intro j
    simpa only [pow_add, mul_assoc] using hpoint (36+j)
  have hB : 0 ≤ B := by norm_num [B, q]
  have halias : ‖∑ k ∈ Finset.range 36, aliasTail panelCauchyCoeff 36 k * u^k‖ ≤
      B / (1-q*R) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range 36, B * (q*R)^k := by
        apply Finset.sum_le_sum
        intro k _
        have hp := norm_aliasTail_le (m := 36) k hq hq1 (by decide) panelCauchyCoeff_bound
        rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
        apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hu k) (by positivity)
          (mul_nonneg hB (pow_nonneg hq _))
        unfold B
        rwa [pow_add, show (50000000000 : ℝ) * (q^k * q^36) / (1-q^36) =
          50000000000 * q^36 / (1-q^36) * q^k by ring] at hp
      _ ≤ B / (1-q*R) := by
        rw [← Finset.mul_sum, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (((hasSum_geometric_of_lt_one hqr hqr1).summable.sum_le_tsum
            _ (fun j _ => pow_nonneg hqr j)).trans_eq
              (hasSum_geometric_of_lt_one hqr hqr1).tsum_eq) hB
  rw [← hsplit]
  simp only [folded, add_mul, Finset.sum_add_distrib, add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add htail halias).trans ?_)
  norm_num [q, R, B]

theorem wide_next_of_sample_disks {s : ℂ} (hs : inWideNextPanel s)
    (h : ∀ j, ‖principalThree (samplePoint j) - recordedSampleCenter j‖ ≤ (5/10^6 : ℝ)) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (100/9 : ℝ) := by
  have hu := wide_scaled_norm hs
  have hr : ‖s-center‖ ≤ (2/5 : ℝ) := by
    rw [scaled, norm_mul, show ‖((100/27 : ℝ) : ℂ)‖ = 100/27 by simp] at hu
    linarith
  have he := wide_remainder hu
  rw [← panelCauchyCoeff_series hr, Finset.sum_range_succ'] at he
  simp only [← Fin.sum_univ_eq_sum_range, pow_zero, mul_one] at he
  let nonconst := ∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)
  change ‖principalThree s - (nonconst + folded panelCauchyCoeff 0)‖ ≤ _ at he
  obtain ⟨h0, hm⟩ := actual_modes_bound h
  have hnon : ‖nonconst‖ ≤ (44/100 : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans hm)
    intro j _
    simp only [dampedMode, sampleDFT_eq_folded, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 63/50), Fin.val_succ]
    rw [mul_comm ((63/50 : ℝ) ^ (j.val+1))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
  have hdiff : ‖principalThree s - folded panelCauchyCoeff 0‖ ≤ (621/1000 : ℝ) := by
    rw [show principalThree s - folded panelCauchyCoeff 0 =
      (principalThree s - (nonconst + folded panelCauchyCoeff 0)) + nonconst by ring]
    exact (norm_add_le _ _).trans ((add_le_add he hnon).trans (by norm_num))
  rw [sampleDFT_eq_folded] at h0
  change (72/100 : ℝ) ≤ ‖folded panelCauchyCoeff 0‖ at h0
  have htri := norm_sub_norm_le (folded panelCauchyCoeff 0) (principalThree s)
  rw [norm_sub_rev] at htri
  have hlow : (9/100 : ℝ) ≤ ‖principalThree s‖ := by linarith
  have hpos := (by norm_num : (0 : ℝ) < 9/100).trans_le hlow
  refine ⟨(mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).2, ?_⟩
  rw [norm_inv, show (100/9 : ℝ) = (9/100 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hlow

#print axioms wide_next_of_sample_disks

end FVLT.PhaseAwarePanels.NextPanel
