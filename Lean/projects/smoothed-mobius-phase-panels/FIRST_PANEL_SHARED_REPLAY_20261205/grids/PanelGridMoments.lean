import PanelGridOuter

/-! A shared five-moment approximation for the central nodes of the panel contour grids. -/

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel.SharedGrid

open scoped Real BigOperators
open Complex Set Metric Zeta.RiemannSiegel PanelContour PanelDisk PanelDerivative

def nodeLogShift (i : ℕ) : ℂ :=
  (⟨nodeLog (rowSign i) (rowIndex i), nodeArg (rowSign i) (rowIndex i)⟩ : ℂ) -
    (Real.log crossing : ℂ)

private theorem rowNode_coordinate {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    |nodeW (rowSign i) (rowIndex i)| ≤ 2 := by
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
  have hl' : (512 : ℝ) ≤ i := by exact_mod_cast hl
  have hr' : (i : ℝ) ≤ 1024 := by exact_mod_cast hr.le
  by_cases h : i < 768
  · simp only [nodeW, rowSign, rowIndex, decide_eq_true h, ite_eq_left h,
      Enclosure.sfrac, ite_true, neg_one_mul, abs_neg, Nat.cast_sub h.le, Nat.cast_ofNat]
    rw [abs_le]
    constructor <;> linarith
  · have h' := Nat.le_of_not_gt h
    simp only [nodeW, rowSign, rowIndex, decide_eq_false h, ite_eq_right h,
      Enclosure.sfrac_false_div, Nat.cast_sub h', Nat.cast_ofNat]
    rw [abs_le]
    constructor <;> linarith

private theorem rowIndex_bound {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    rowIndex i ≤ 768 := by
  obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
  unfold rowIndex
  split <;> omega

private theorem rowLog_eq {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    nodeLogShift i = Complex.log (diskLine (nodeW (rowSign i) (rowIndex i) : ℂ)) -
      (Real.log crossing : ℂ) := by
  unfold nodeLogShift
  congr 1
  have h := rowIndex_bound hi
  rw [diskLine_ofReal]
  have hline : line crossing (nodeW (rowSign i) (rowIndex i)) =
      ⟨nodeU (rowSign i) (rowIndex i), nodeW (rowSign i) (rowIndex i)⟩ := by
    apply Complex.ext
    · rw [line_re]
      exact (nodeU_eq h _).symm
    · exact line_im ..
  rw [hline]
  exact Complex.ext (nodeLog_eq _ _).symm (nodeArg_eq h _).symm

private theorem diskLine_near_crossing {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖diskLine w - (crossing : ℂ)‖ ≤ 4 := by
  unfold diskLine
  rw [add_sub_cancel_left, norm_mul]
  have hv : ‖(1 : ℂ) + I‖ ≤ 2 := by
    simpa only [norm_one, Complex.norm_I, one_add_one_eq_two] using norm_add_le (1 : ℂ) I
  nlinarith [mul_le_mul hv hw (norm_nonneg w) (by norm_num : (0 : ℝ) ≤ 2)]

private theorem diskLine_re_of_norm {w : ℂ} (hw : ‖w‖ ≤ 2) :
    crossing - 4 ≤ (diskLine w).re := by
  have h := (Complex.abs_re_le_norm _).trans (diskLine_near_crossing hw)
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h
  linarith [h.1]

private theorem log_line_variation {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖Complex.log (diskLine w) - (Real.log crossing : ℂ)‖ ≤ (6 / 10^6 : ℝ) := by
  let ball := closedBall (0 : ℂ) 2
  have hnorm (v : ℂ) (hv : v ∈ ball) : ‖v‖ ≤ 2 := by
    simpa [ball, mem_closedBall, dist_zero_right] using hv
  have hder (v : ℂ) (hv : v ∈ ball) :
      HasDerivWithinAt (Complex.log ∘ diskLine) ((1 + I) / diskLine v) ball v := by
    have hlow := diskLine_re_of_norm (hnorm v hv)
    have hp : 0 < (diskLine v).re := by
      norm_num [crossing] at hlow
      linarith
    exact ((line_hasDerivAt v).clog (Complex.mem_slitPlane_iff.mpr (Or.inl hp))).hasDerivWithinAt
  have hB (v : ℂ) (hv : v ∈ ball) : ‖(1 + I) / diskLine v‖ ≤ (3 / 10^6 : ℝ) := by
    have hlow := (diskLine_re_of_norm (hnorm v hv)).trans (Complex.re_le_norm _)
    have hden : 0 < ‖diskLine v‖ := by norm_num [crossing] at hlow; linarith
    have hspeed : ‖(1 : ℂ) + I‖ ≤ 2 := by
      simpa only [norm_one, Complex.norm_I, one_add_one_eq_two] using norm_add_le (1 : ℂ) I
    rw [norm_div, div_le_iff₀ hden]
    norm_num [crossing] at hlow
    linarith
  have h0 : (0 : ℂ) ∈ ball := mem_closedBall_self (by norm_num)
  have hw' : w ∈ ball := by simpa [ball, mem_closedBall, dist_zero_right] using hw
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hB
    (convex_closedBall _ _) h0 hw'
  change ‖Complex.log (diskLine w) - Complex.log (diskLine 0)‖ ≤
    (3 / 10^6 : ℝ) * ‖w - 0‖ at h
  rw [show diskLine 0 = (crossing : ℂ) by simp [diskLine], ← Complex.ofReal_log crossing_pos.le, sub_zero] at h
  -- Rewriting diskLine at zero leaves the desired first log unchanged up to definition.
  exact h.trans (by linarith)

private theorem nodeLogShift_bound {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    ‖nodeLogShift i‖ ≤ (6 / 10^6 : ℝ) := by
  rw [rowLog_eq hi]
  apply log_line_variation
  simpa only [Complex.norm_real, Real.norm_eq_abs] using rowNode_coordinate hi

private theorem gridRow_factor {s c : ℂ} {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    gridRow s.im s.re i = gridRow c.im c.re i *
      Complex.exp (-(s-c) * (Real.log crossing : ℂ)) *
      Complex.exp (-(s-c) * nodeLogShift i) := by
  let w := nodeW (rowSign i) (rowIndex i)
  have hw : ‖(w : ℂ)‖ ≤ 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using rowNode_coordinate hi
  have hre : 0 < (diskLine (w : ℂ)).re := by
    have h := diskLine_re_of_norm hw
    norm_num [crossing] at h
    linarith
  have hgrid (z : ℂ) : gridRow z.im z.re i = principalIntegrand z (w : ℂ) := by
    rw [gridRow, gridEval_eq_contour (rowIndex_bound hi), contourIntegrand, ← diskLine_ofReal]
    exact integrand_eq_principal z hre
  rw [hgrid s, hgrid c, principalIntegrand, principalIntegrand, rowLog_eq hi]
  change _ = _ * Complex.exp (-(s-c) * (Complex.log (diskLine (w : ℂ)) - ↑(Real.log crossing)))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  unfold principalExponent
  ring

private theorem row_at_center_bound {c : ℂ} (ht : HeightOK c.im)
    (hc : -(1/4 : ℝ) ≤ c.re) {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    ‖gridRow c.im c.re i‖ ≤ 128 := by
  let w := nodeW (rowSign i) (rowIndex i)
  have hw : |w| ≤ 2 := rowNode_coordinate hi
  have hph : Zeta.RiemannSiegel.phase c.im crossing w ≤ 1/3 := by
    nlinarith [sample_phase_le ht w, sq_nonneg (|w| - 1 / 3)]
  have he : Real.exp (1 / 3 : ℝ) ≤ 2 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  rw [gridRow, gridEval_eq_contour (rowIndex_bound hi)]
  exact (contour_integrand_center_bound_of_phase hc (hw.trans (by norm_num)) hph).trans
    (by linarith)

theorem log_crossing_bound : 0 ≤ Real.log crossing ∧ Real.log crossing ≤ 14 := by
  have h : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he : (27 / 10 : ℝ)^14 ≤ Real.exp 14 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27/10) h 14
  exact ⟨Real.log_nonneg (by norm_num [crossing]),
    (Real.log_le_iff_le_exp crossing_pos).2 ((by norm_num [crossing] :
      crossing ≤ (27/10 : ℝ)^14).trans he)⟩

theorem factor_bound {δ : ℂ} (hδ : ‖δ‖ ≤ (3/4 : ℝ)) :
    ‖Complex.exp (-δ * (Real.log crossing : ℂ))‖ ≤ (3 : ℝ)^11 := by
  have hx : ‖-δ * (Real.log crossing : ℂ)‖ ≤ 11 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg log_crossing_bound.1]
    exact (mul_le_mul hδ log_crossing_bound.2 log_crossing_bound.1 (by norm_num)).trans (by norm_num)
  rw [Complex.norm_exp]
  have h : Real.exp 11 ≤ (3 : ℝ)^11 := by
    simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le 11
  exact (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hx)).trans h

def gridMomentTerm (t σ : ℝ) (k i : ℕ) : ℂ := gridRow t σ i * nodeLogShift i ^ k

def gridMomentRange (t σ : ℝ) (k a b : ℕ) : ℂ :=
  ∑ i ∈ Finset.Ico a b, gridMomentTerm t σ k i

def gridMoment (c : ℂ) (k : ℕ) : ℂ := gridMomentRange c.im c.re k 512 1024

def gridModel (c δ : ℂ) : ℂ :=
  Complex.exp (-δ * (Real.log crossing : ℂ)) *
    ∑ k ∈ Finset.range 5, gridMoment c k * (-δ)^k / k.factorial

private theorem grid_row_error {s c : ℂ} (ht : HeightOK c.im) (hc : -(1/4 : ℝ) ≤ c.re)
    (hδ : ‖s-c‖ ≤ (3/4 : ℝ)) {i : ℕ} (hi : i ∈ Finset.Ico 512 1024) :
    ‖gridRow s.im s.re i - gridRow c.im c.re i * Complex.exp (-(s-c) * (Real.log crossing : ℂ)) *
      (∑ k ∈ Finset.range 5, (-(s-c) * nodeLogShift i)^k / k.factorial)‖ ≤ (1 / 10^18 : ℝ) := by
  let x := -(s-c) * nodeLogShift i
  have hx : ‖x‖ ≤ (1/10^5 : ℝ) := by
    change ‖-(s-c) * nodeLogShift i‖ ≤ _
    rw [norm_mul, norm_neg]
    exact (mul_le_mul hδ (nodeLogShift_bound hi) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have he := Complex.exp_bound' (x := x) (n := 5) (by norm_num; linarith)
  have hseries : ‖Complex.exp x - ∑ k ∈ Finset.range 5, x^k/k.factorial‖ ≤ (1/10^26 : ℝ) := by
    refine he.trans ?_
    calc
      _ ≤ (1/10^5 : ℝ)^5 / ((5 : ℕ).factorial : ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  rw [gridRow_factor (s := s) (c := c) hi, ← mul_sub, norm_mul, norm_mul]
  change _ * ‖Complex.exp x - ∑ k ∈ Finset.range 5, x^k / k.factorial‖ ≤ _
  exact (mul_le_mul
    (mul_le_mul (row_at_center_bound ht hc hi) (factor_bound hδ) (norm_nonneg _) (by positivity))
    hseries (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem central_grid_model_error {s c : ℂ} (ht : HeightOK c.im) (hc : -(1/4 : ℝ) ≤ c.re)
    (hδ : ‖s-c‖ ≤ (3/4 : ℝ)) :
    ‖gridRange s.im s.re 512 1024 - gridModel c (s-c)‖ ≤ (1 / 10^15 : ℝ) := by
  have hpol : gridModel c (s-c) = ∑ i ∈ Finset.Ico 512 1024,
      gridRow c.im c.re i * Complex.exp (-(s-c) * (Real.log crossing : ℂ)) *
        (∑ k ∈ Finset.range 5, (-(s-c) * nodeLogShift i)^k / k.factorial) := by
    simp only [gridModel, gridMoment, gridMomentRange, gridMomentTerm, div_eq_mul_inv,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow]
    ring
  unfold gridRange
  rw [hpol, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => grid_row_error ht hc hδ hi)).trans ?_)
  norm_num [Nat.card_Ico]

end FVLT.PhaseAwarePanels.FirstPanel.SharedGrid
