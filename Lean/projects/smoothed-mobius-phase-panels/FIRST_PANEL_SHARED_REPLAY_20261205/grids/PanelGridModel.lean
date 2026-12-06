import PanelGridMomentBounds

/-! Propagate the five certified moments to the exact contour quadrature. -/

noncomputable section
namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open scoped Real BigOperators
open Complex PanelContour PanelEndpoint

def approxPolynomial (δ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 5, momentApprox k * (-δ)^k / k.factorial

def approxGridModel (δ : ℂ) : ℂ :=
  Complex.exp (-δ * (Real.log crossing : ℂ)) * approxPolynomial δ

private theorem monomial_difference {δ : ℂ} (hδ : ‖δ‖ ≤ (3/4 : ℝ)) {k : ℕ}
    (hk : k ∈ Finset.range 5) :
    ‖(gridMoment momentCenter k - momentApprox k) * (-δ)^k / k.factorial‖ ≤
      (16 / 10^24 : ℝ) := by
  have hfac : 1 ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hp : ‖δ‖^k ≤ 1 := pow_le_one₀ (norm_nonneg _) (hδ.trans (by norm_num))
  rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
  refine (div_le_self (by positivity) hfac).trans ?_
  exact (mul_le_mul (momentDisk (Finset.mem_range.mp hk)) hp (by positivity)
    (by norm_num)).trans (by norm_num)

theorem approx_model_error {δ : ℂ} (hδ : ‖δ‖ ≤ (3/4 : ℝ)) :
    ‖gridModel momentCenter δ - approxGridModel δ‖ ≤ (1 / 10^16 : ℝ) := by
  unfold gridModel approxGridModel approxPolynomial
  simp only [← mul_sub, ← Finset.sum_sub_distrib, ← sub_div, ← sub_mul, norm_mul]
  refine (mul_le_mul (factor_bound hδ) ?_ (norm_nonneg _) (by positivity)).trans
    (show (3 : ℝ)^11 * (5 * (16 / 10^24)) ≤ 1 / 10^16 by norm_num)
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k hk =>
    monomial_difference hδ hk)).trans (by norm_num))

def rawGridCenter (p : ℂ) : ℂ := (64 : ℂ) * (1 - I) * p

private theorem grid_normalization (p : ℂ) :
    (1 + I) * ((1 / 128 : ℝ) • rawGridCenter p) = p := by
  rw [Complex.real_smul, rawGridCenter]
  push_cast
  have h : (1 + I) * ((1 / 128 : ℂ) * (64 * (1 - I))) = 1 := by
    calc
      _ = (1 / 2 : ℂ) * (1 - I^2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  calc
    _ = ((1 + I) * ((1 / 128 : ℂ) * (64 * (1 - I)))) * p := by ring
    _ = p := by rw [h, one_mul]

theorem grid_disk_of_model {s p : ℂ} (ht : HeightOK s.im) (hσ : -(1/4 : ℝ) ≤ s.re)
    (hs : |s.re| ≤ 2) (hδ : ‖s-momentCenter‖ ≤ (3/4 : ℝ))
    (hnum : ‖approxGridModel (s-momentCenter) - rawGridCenter p‖ ≤ (1 / 10^14 : ℝ)) :
    ‖contourGrid s - p‖ ≤ (2 / 10^14 : ℝ) := by
  have hshift := central_grid_model_error (c := momentCenter) (s := s)
    (by norm_num [HeightOK, momentCenter, Enclosure.sfrac]) (by norm_num [momentCenter, Enclosure.sfrac]) hδ
  have hmodel := approx_model_error hδ
  have hC : ‖gridRange s.im s.re 512 1024 - rawGridCenter p‖ ≤ (2 / 10^14 : ℝ) := by
    calc
      _ = ‖(gridRange s.im s.re 512 1024 - gridModel momentCenter (s-momentCenter)) +
          (gridModel momentCenter (s-momentCenter) - approxGridModel (s-momentCenter)) +
          (approxGridModel (s-momentCenter) - rawGridCenter p)‖ := by congr 1; ring
      _ ≤ _ := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hshift hmodel)) hnum)).trans (by norm_num)
  have hL : ‖gridRange s.im s.re 0 512 - 0‖ ≤ (512 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound ht hσ (a := 0) (b := 512) (by norm_num)
      (fun i hi => Or.inl (Finset.mem_Ico.mp hi).2.le)
    simpa [div_eq_mul_inv] using h
  have hR : ‖gridRange s.im s.re 1024 1537 - 0‖ ≤ (513 / 10^17 : ℝ) := by
    have h := gridRange_outer_bound ht hσ (a := 1024) (b := 1537) (by norm_num)
      (fun i hi => Or.inr (Finset.mem_Ico.mp hi).1)
    simpa [div_eq_mul_inv] using h
  have hCR := gridRange_join_disk (by decide) (by decide) hC hR
  have h := gridRange_join_disk (by decide) (by decide) hL hCR
  simp only [add_zero, zero_add] at h
  have hf := contourGrid_of_range_disk ht hσ hs (h.trans (by norm_num))
  simpa only [grid_normalization] using hf

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
