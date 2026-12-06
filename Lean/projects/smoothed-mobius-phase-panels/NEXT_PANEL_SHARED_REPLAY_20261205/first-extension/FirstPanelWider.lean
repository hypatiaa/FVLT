module
public import FirstPanelWiderBudget

@[expose] public section

open scoped BigOperators Real NNReal ENNReal
open Complex Metric

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel

/-- The same height interval as the first panel, with its left edge at 18/25. -/
def inWiderFirstPanel (s : ℂ) : Prop :=
  18 / 25 ≤ s.re ∧ s.re ≤ 1 ∧ height - 2 ≤ s.im ∧ s.im ≤ height - 3 / 2

private theorem wider_scaled_norm {s : ℂ} (hs : inWiderFirstPanel s) :
    ‖scaled s‖ ≤ (1259 / 1000 : ℝ) := by
  rcases hs with ⟨h1, h2, h3, h4⟩
  have hr : -(23 / 100 : ℝ) ≤ (s - center).re ∧ (s - center).re ≤ 23 / 100 := by
    simp [center]
    constructor <;> linarith
  have hi : -(1 / 4 : ℝ) ≤ (s - center).im ∧ (s - center).im ≤ 1 / 4 := by
    simp [center]
    constructor <;> linarith
  have hr2 : (s - center).re ^ 2 ≤ (23 / 100 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (by linarith [hr.1] :
      0 ≤ (23 / 100 : ℝ) + (s - center).re)]
  have hi2 : (s - center).im ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith [hi.1] :
      0 ≤ (1 / 4 : ℝ) + (s - center).im)]
  have hsq : ‖s - center‖ ^ 2 ≤ (33993 / 100000 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hn : ‖s - center‖ ≤ (33993 / 100000 : ℝ) := by
    nlinarith [norm_nonneg (s - center)]
  rw [scaled, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith

/-- The Cauchy series used by the sample DFT extends to the original analytic disk. -/
private theorem panel_series_on_outer {s : ℂ} (hs : ‖s - center‖ < (18 / 25 : ℝ)) :
    principalThree s = ∑' n : ℕ, panelCauchyCoeff n * scaled s ^ n := by
  let R : ℝ≥0 := ⟨18/25, by norm_num⟩
  have hR : 0 < R := by change (0 : ℝ) < 18 / 25; norm_num
  have hdiff : DifferentiableOn ℂ principalThree (closedBall center (18 / 25 : ℝ)) := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro hz1
      subst z
      have h := Complex.abs_im_le_norm (1 - center)
      rw [mem_closedBall, dist_eq_norm] at hz
      norm_num [center, height, Complex.sub_im] at h hz
      linarith
    unfold principalThree
    exact (((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.neg.const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0)))).mul
      (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hp := hdiff.hasFPowerSeriesOnBall (R := R) hR
  have hball : s ∈ Metric.eball center (R : ENNReal) := by
    rw [Metric.mem_eball, edist_nndist, ENNReal.coe_lt_coe]
    have hd : dist s center < (R : ℝ) := by rwa [dist_eq_norm]
    exact_mod_cast hd
  rw [← (hp.hasSum_sub hball).tsum_eq]
  apply tsum_congr
  intro n
  have hh : s - center = (27 / 100 : ℂ) * scaled s := by
    unfold scaled
    push_cast
    ring
  change cauchyPowerSeries principalThree center (18 / 25 : ℝ) n (fun _ => s - center) = _
  simp only [panelCauchyCoeff, cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hh, mul_pow]
  ring

/-- Taylor propagation for |u| ≤ B. The tail gains B^m; aliases carry the retained powers separately. -/
private theorem norm_series_sub_folded_wide {a : ℕ → ℂ} {M Q B : ℝ} {m : ℕ} {u : ℂ}
    (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hQ1 : Q < 1) (hB : 0 ≤ B) (hQB : Q * B < 1)
    (hm : 0 < m) (hu : ‖u‖ ≤ B) (ha : ∀ n, ‖a n‖ ≤ M * Q ^ n) :
    ‖(∑' n : ℕ, a n * u ^ n) -
      (∑ k ∈ Finset.range m, (a k + aliasTail a m k) * u ^ k)‖ ≤
    M * (Q * B) ^ m / (1 - Q * B) + (M * Q ^ m / (1 - Q ^ m)) / (1 - Q * B) := by
  have hqb : 0 ≤ Q * B := mul_nonneg hQ hB
  have hbound (n : ℕ) : ‖a n * u ^ n‖ ≤ M * (Q * B) ^ n := by
    rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
    exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hu _) (pow_nonneg (norm_nonneg _) _) (by positivity)
  have ht : ‖taylorTail a m u‖ ≤ M * (Q * B) ^ m / (1 - Q * B) := by
    apply norm_tsum_le_geometric hqb hQB
    intro j
    simpa [pow_add, mul_assoc] using hbound (m+j)
  have hinv : 0 ≤ M * Q ^ m / (1 - Q ^ m) := by
    exact div_nonneg (mul_nonneg hM (pow_nonneg hQ _)) (sub_nonneg.mpr (pow_lt_one₀ hQ hQ1 hm.ne').le)
  have hf : ‖∑ k ∈ Finset.range m, aliasTail a m k * u ^ k‖ ≤
      (M * Q ^ m / (1 - Q ^ m)) / (1 - Q * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range m, (M * Q ^ m / (1 - Q ^ m)) * (Q * B) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, norm_pow, mul_pow, ← mul_assoc]
        apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hu _) (by positivity) (by positivity)
        convert norm_aliasTail_le k hQ hQ1 hm ha using 1
        rw [pow_add]
        ring
      _ = (M * Q ^ m / (1 - Q ^ m)) * (∑ k ∈ Finset.range m, (Q * B) ^ k) := by
        rw [Finset.mul_sum]
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((hasSum_geometric_of_lt_one hqb hQB).summable.sum_le_tsum
          (Finset.range m) (fun n _ => pow_nonneg hqb n) |>.trans_eq
          (hasSum_geometric_of_lt_one hqb hQB).tsum_eq) hinv
  have hg := (hasSum_geometric_of_lt_one hqb hQB).mul_left M
  have hs : Summable (fun n : ℕ => a n * u ^ n) := hg.summable.of_norm_bounded hbound
  have hsplit : (∑ k ∈ Finset.range m, a k * u ^ k) + taylorTail a m u = ∑' n : ℕ, a n * u ^ n := by
    simpa only [taylorTail, Nat.add_comm m] using hs.sum_add_tsum_nat_add m
  rw [← hsplit]
  simp only [add_mul, Finset.sum_add_distrib, add_sub_add_left_eq_sub]
  exact (norm_sub_le _ _).trans (add_le_add ht hf)

private theorem weighted_cap_total :
    (∑ j : Fin 35, (((WiderBudget.caps j : ℝ) + 2) / 10^10) *
      (1259/950 : ℝ) ^ (j.val+1)) ≤ 349/1000 := by
  have hi : (∑ j : Fin 35, ((WiderBudget.caps j : ℝ) + 2) * (1259 : ℝ) ^ (j.val+1) *
      950 ^ (35-(j.val+1))) * 1000 ≤ (349 : ℝ) * 10^10 * 950^35 := by
    exact_mod_cast WiderBudget.weightedCapSumInteger
  have hpos : (0 : ℝ) < 10^10 * 950^35 := by positivity
  apply le_of_mul_le_mul_right _ hpos
  rw [Finset.sum_mul]
  have ht : (∑ j : Fin 35, ((((WiderBudget.caps j : ℝ) + 2) / 10^10) *
      (1259/950 : ℝ) ^ (j.val+1)) * (10^10 * 950^35)) =
      ∑ j : Fin 35, ((WiderBudget.caps j : ℝ) + 2) * (1259 : ℝ) ^ (j.val+1) * 950 ^ (35-(j.val+1)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hpow : 35 = (j.val+1) + (35-(j.val+1)) := by omega
    rw [div_pow, show (950 : ℝ)^35 = 950^(j.val+1) * 950^(35-(j.val+1)) by
      rw [← pow_add, ← hpow]]
    field_simp
  rw [ht]
  linarith

private theorem wider_modes {u : ℂ} (hu : ‖u‖ ≤ (1259/1000 : ℝ)) :
    ‖∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * u ^ (j.val+1)‖ ≤ (349/1000 : ℝ) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans weighted_cap_total)
  intro j _
  rw [norm_mul, norm_pow]
  change ‖folded panelCauchyCoeff j.succ.val‖ * _ ≤ _
  rw [← sampleDFT_eq_folded j.succ]
  calc
    _ ≤ ‖sampleDFT j.succ‖ * (1259/1000 : ℝ) ^ (j.val+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (norm_nonneg _)
    _ = ‖dampedMode sampleDFT j‖ * (1259/950 : ℝ) ^ (j.val+1) := by
      rw [dampedMode, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 19/20), mul_comm ((19/20 : ℝ) ^ (j.val+1)),
        mul_assoc, ← mul_pow]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (WiderBudget.certifiedDampedMode j) (by positivity)

/-- The unchanged 36 certified circle values enclose the full wider rectangle. -/
theorem firstPhasePanel_wider_lower {s : ℂ} (hs : inWiderFirstPanel s) :
    (1 / 5 : ℝ) ≤ ‖principalThree s‖ := by
  have hu := wider_scaled_norm hs
  have hr : ‖s-center‖ < (18/25 : ℝ) := by
    rw [scaled, norm_mul, show ‖((100 / 27 : ℝ) : ℂ)‖ = 100 / 27 by simp] at hu
    linarith
  have he := norm_series_sub_folded_wide (m := 36) (u := scaled s)
    (M := 50000000000) (Q := q) (B := 1259 / 1000) (by positivity) (by norm_num [q])
    (by norm_num [q]) (by norm_num) (by norm_num [q]) (by decide) hu panelCauchyCoeff_bound
  rw [← panel_series_on_outer hr, Finset.sum_range_succ'] at he
  simp only [← Fin.sum_univ_eq_sum_range, pow_zero, mul_one] at he
  change ‖principalThree s - ((∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) +
    folded panelCauchyCoeff 0)‖ ≤ _ at he
  have hErr : (50000000000 : ℝ) * (q * (1259/1000))^36 / (1-q*(1259/1000)) +
      (50000000000 * q^36 / (1-q^36)) / (1-q*(1259/1000)) ≤ 175/1000 := by
    norm_num [q]
  have hDiff : ‖principalThree s - folded panelCauchyCoeff 0‖ ≤ (349/1000 : ℝ) + 175/1000 := by
    rw [show principalThree s - folded panelCauchyCoeff 0 =
      (principalThree s - ((∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) +
        folded panelCauchyCoeff 0)) + (∑ j : Fin 35, folded panelCauchyCoeff (j.val+1) * scaled s^(j.val+1)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (he.trans hErr) (wider_modes hu)) |>.trans_eq (by ring)
  have hTri := norm_sub_norm_le (folded panelCauchyCoeff 0) (principalThree s)
  rw [norm_sub_rev] at hTri
  have h0 := WiderBudget.sampleConstantLower
  rw [sampleDFT_eq_folded] at h0
  change (7255 / 10000 : ℝ) ≤ ‖folded panelCauchyCoeff 0‖ at h0
  linarith

theorem firstPhasePanel_wider {s : ℂ} (hs : inWiderFirstPanel s) :
    riemannZeta s ≠ 0 ∧ ‖(principalThree s)⁻¹‖ ≤ (5 : ℝ) := by
  have hL := firstPhasePanel_wider_lower hs
  have hpos : 0 < ‖principalThree s‖ := (by norm_num : (0 : ℝ) < 1/5).trans_le hL
  refine ⟨(mul_ne_zero_iff.mp (norm_pos_iff.mp hpos)).2, ?_⟩
  rw [norm_inv, show (5 : ℝ) = (1/5 : ℝ)⁻¹ by norm_num]
  exact inv_anti₀ (by norm_num) hL

#print axioms firstPhasePanel_wider_lower
#print axioms firstPhasePanel_wider

end FVLT.PhaseAwarePanels.FirstPanel
