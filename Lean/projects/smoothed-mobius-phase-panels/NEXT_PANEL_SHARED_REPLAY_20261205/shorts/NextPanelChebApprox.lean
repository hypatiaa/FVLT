module

public import NextPanelChebCos
public import NextPanelChebData
public import FirstSampleAnalytic

/-! A Chebyshev truncation bound using only the first 23 old moments. -/

@[expose] public section

open scoped BigOperators Nat
open Complex

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

noncomputable section

def smallExpPoly (z : ℂ) : ℂ := ∑ k ∈ Finset.range 46, z^k / (k ! : ℂ)

def nextChebCoeff (z : ℂ) (j : ℕ) : ℂ :=
  ∑ n ∈ Finset.range 46, z^n / (n ! : ℂ) * (1/2 : ℂ)^n * (chebLane n j : ℂ)

def chebPart (z : ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range 23, nextChebCoeff z k * nextCheb (k : ℤ) x

private theorem cheb_fiber (n : ℕ) (hn : n < 46) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) * nextCheb (2*(k : ℤ)-n) x) =
      ∑ j ∈ Finset.range 46, (chebLane n j : ℂ) * nextCheb (j : ℤ) x := by
  let g (k : ℕ) := (2*(k : ℤ)-n).natAbs
  have hg (k : ℕ) (hk : k ∈ Finset.range (n+1)) : g k ∈ Finset.range 46 := by
    have hk' := Finset.mem_range.mp hk
    rw [Finset.mem_range]
    dsimp [g]
    omega
  calc
    _ = ∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) * nextCheb (g k : ℤ) x := by
      apply Finset.sum_congr rfl
      intro k _
      rw [cheb_abs_index]
    _ = ∑ j ∈ Finset.range 46, ∑ k ∈ (Finset.range (n+1)).filter (fun k => g k=j),
          (n.choose k : ℂ) * nextCheb (g k : ℤ) x :=
      (Finset.sum_fiberwise_of_maps_to hg _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [chebLane, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k hk
      have he : g k = j := (Finset.mem_filter.mp hk).2
      rw [he]

theorem smallExpPoly_as_cheb (z : ℂ) {x : ℝ} (hx : |x| ≤ 1) :
    smallExpPoly (z * (x : ℂ)) =
      ∑ k ∈ Finset.range 46, nextChebCoeff z k * nextCheb (k : ℤ) x := by
  unfold smallExpPoly nextChebCoeff
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  have hp := cheb_expand_pow n hx
  rw [cheb_fiber n (Finset.mem_range.mp hn)] at hp
  rw [mul_pow, hp]
  calc
    _ = (z^n / (n ! : ℂ) * (1/2 : ℂ)^n) *
        ∑ k ∈ Finset.range 46, (chebLane n k : ℂ) * nextCheb (k : ℤ) x := by ring
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k hk; ring

private theorem smallExpPoly_err {z : ℂ} (hz : ‖z‖ ≤ (11/2 : ℝ)) :
    ‖Complex.exp z - smallExpPoly z‖ ≤ (5/10^24 : ℝ) := by
  unfold smallExpPoly
  have hs := Complex.exp_bound' (x := z) (n := 46) (by norm_num; linarith)
  refine hs.trans ?_
  calc
    _ ≤ (11/2 : ℝ)^46 / ((46 : ℕ)! : ℝ) * 2 := by gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

private theorem exp_small_arg {z : ℂ} (hz : ‖z‖ ≤ (11/2 : ℝ)) :
    ‖Complex.exp z‖ ≤ 729 := by
  have hr : z.re ≤ 6 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hz.trans (by norm_num)))
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp 6 := Real.exp_le_exp.mpr hr
    _ = (Real.exp 1)^6 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le 6).trans_eq (by norm_num)

private theorem small_exp_product {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ (11/2 : ℝ)) (hx : |x| ≤ 1) :
    ‖Complex.exp (z * (1+(x : ℂ))) - smallExpPoly z * smallExpPoly (z * (x : ℂ))‖ ≤
      (1/10^20 : ℝ) := by
  have hzx : ‖z * (x : ℂ)‖ ≤ (11/2 : ℝ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul hz hx (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hz' := smallExpPoly_err hz
  have hx' := smallExpPoly_err hzx
  have hzexp := exp_small_arg hz
  have hxexp := exp_small_arg hzx
  have hzpoly : ‖smallExpPoly z‖ ≤ 730 := by
    linarith [(norm_sub_norm_le (Complex.exp z) (smallExpPoly z)).trans hz',
      (norm_sub_norm_le (smallExpPoly z) (Complex.exp z)).trans
        (by simpa only [norm_sub_rev] using hz')]
  rw [mul_add, mul_one, Complex.exp_add]
  rw [show Complex.exp z * Complex.exp (z*(x : ℂ)) -
      smallExpPoly z*smallExpPoly (z*(x : ℂ)) =
      (Complex.exp z-smallExpPoly z)*Complex.exp (z*(x : ℂ)) +
        smallExpPoly z*(Complex.exp (z*(x : ℂ))-smallExpPoly (z*(x : ℂ))) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hz' hxexp (norm_nonneg _) (by norm_num))
    (mul_le_mul hzpoly hx' (norm_nonneg _) (by norm_num))).trans (by norm_num)

theorem cheb_point_error {z : ℂ} {x : ℝ} (hz : ‖z‖ ≤ (11/2 : ℝ)) (hx : |x| ≤ 1) :
    ‖Complex.exp (z * (1+(x : ℂ))) - smallExpPoly z * chebPart z x‖ ≤
      (1/10^20 : ℝ) + ‖smallExpPoly z‖ *
        ∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff z k‖ := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun k => nextChebCoeff z k * nextCheb (k : ℤ) x) (by norm_num : (23 : ℕ) ≤ 46)
  have hdiff :
      smallExpPoly (z*(x:ℂ)) - chebPart z x =
        ∑ k ∈ Finset.Ico 23 46, nextChebCoeff z k * nextCheb (k : ℤ) x := by
    rw [smallExpPoly_as_cheb z hx, ← hsplit, chebPart, add_sub_cancel_left]
  have ht : ‖smallExpPoly (z*(x:ℂ)) - chebPart z x‖ ≤ ∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff z k‖ := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (cheb_norm k hx) (norm_nonneg _)).trans_eq (mul_one _)
  have hp := small_exp_product hz hx
  rw [show Complex.exp (z*(1+(x:ℂ)))-smallExpPoly z*chebPart z x =
    (Complex.exp (z*(1+(x:ℂ)))-smallExpPoly z*smallExpPoly (z*(x:ℂ))) +
    smallExpPoly z*(smallExpPoly (z*(x:ℂ))-chebPart z x) by ring]
  refine (norm_add_le _ _).trans (add_le_add hp ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

/-- The relevant real logarithms fit in a short, positive interval. -/
theorem log_index_bound {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 691008) :
    0 ≤ Real.log n ∧ Real.log n ≤ (27/2 : ℝ) := by
  have h1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN' : (n : ℝ) ≤ 691008 := by exact_mod_cast hN
  have hE : (19/7 : ℝ)^27 ≤ Real.exp 27 := by
    rw [show (27 : ℝ) = (27 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num)
      (show (19/7 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 27
  have hsq : (n : ℝ)^2 ≤ Real.exp 27 :=
    (pow_le_pow_left₀ (by positivity) hN' 2).trans ((by norm_num : (691008 : ℝ)^2 ≤ (19/7 : ℝ)^27).trans hE)
  have hl := (Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < (n : ℝ)^2)).2 hsq
  rw [Real.log_pow] at hl
  exact ⟨Real.log_nonneg h1, by norm_num at hl; linarith⟩

end
end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
