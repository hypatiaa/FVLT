import FirstSampleAnalytic

/-! Reuse one high-phase calculation for every short sum on the sampling circle. -/

open scoped BigOperators Real Nat
open Complex

noncomputable section

namespace FVLT.PhaseAwarePanels.FirstPanel

def shortSumMoment (c : ℂ) (k : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 691008, (n : ℂ)^(-c) * (-(Real.log n : ℂ))^k / k.factorial

def shortSumMomentPoly (c δ : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 46, shortSumMoment c k * δ^k

private theorem log_short_index {n : ℕ} (hn : n ∈ Finset.Icc 1 691008) :
    (0 : ℝ) ≤ Real.log n ∧ Real.log n ≤ 20 := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hl
  refine ⟨Real.log_nonneg h1, (Real.log_le_iff_le_exp (by positivity)).2 ?_⟩
  have he : (2 : ℝ)^20 ≤ Real.exp 20 := by
    simpa [← Real.exp_nat_mul] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) Real.exp_one_gt_two.le 20
  exact (show (n : ℝ) ≤ 691008 by exact_mod_cast hu).trans ((by norm_num : (691008 : ℝ) ≤ 2^20).trans he)

private theorem short_index_error {c δ : ℂ} (hc : 0 ≤ c.re) (hδ : ‖δ‖ ≤ (7/25 : ℝ))
    {n : ℕ} (hn : n ∈ Finset.Icc 1 691008) :
    ‖(n : ℂ)^(-(c + δ)) - (n : ℂ)^(-c) *
      (∑ k ∈ Finset.range 46, (-(Real.log n : ℂ) * δ)^k / k.factorial)‖ ≤
        (1 / (4 * 10^21) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnp : (0 : ℝ) < n := by linarith
  have hm : ‖(n : ℂ)^(-c)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnp, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  let x := -(Real.log n : ℂ) * δ
  have hx : ‖x‖ ≤ 6 := by
    change ‖-(Real.log n : ℂ) * δ‖ ≤ 6
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (log_short_index hn).1]
    exact (mul_le_mul (log_short_index hn).2 hδ (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hsplit : (n : ℂ)^(-(c+δ)) = (n : ℂ)^(-c) * Complex.exp x := by
    rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hnp.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hnp.ne'), ← Complex.ofReal_log hnp.le,
      ← Complex.exp_add]
    congr 1
    unfold x
    ring
  rw [hsplit, ← mul_sub, norm_mul]
  have hseries := Complex.exp_bound' (x := x) (n := 46) (by norm_num; linarith)
  have hbound : ‖Complex.exp x - ∑ k ∈ Finset.range 46, x^k / k.factorial‖ ≤ (1/(4*10^21) : ℝ) := by
    refine hseries.trans ?_
    calc
      _ ≤ (6 : ℝ)^46 / ((46 : ℕ).factorial : ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial]
  exact (mul_le_mul hm hbound (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- A common polynomial in the complex offset encloses every short sum on the sample circle.
The same statement applies at the reflected center. -/
theorem shared_short_sum_error {c δ : ℂ} (hc : 0 ≤ c.re) (hδ : ‖δ‖ ≤ (7/25 : ℝ)) :
    ‖FirstSample.rsSum (c + δ) 691008 - shortSumMomentPoly c δ‖ ≤ (2 / 10^16 : ℝ) := by
  have hpoly : shortSumMomentPoly c δ = ∑ n ∈ Finset.Icc (1 : ℕ) 691008,
      (n : ℂ)^(-c) * (∑ k ∈ Finset.range 46, (-(Real.log n : ℂ)*δ)^k / k.factorial) := by
    simp only [shortSumMomentPoly, shortSumMoment, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [mul_pow]
    ring
  unfold FirstSample.rsSum
  rw [hpoly, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n hn => short_index_error hc hδ hn)).trans ?_)
  norm_num [Nat.card_Icc]

#print axioms shared_short_sum_error

end FVLT.PhaseAwarePanels.FirstPanel
