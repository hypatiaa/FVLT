module

public import NextPanelChebMomentModel
public import NextPanelChebBudget
public import PanelSharedMomentDisks

/-! The completed 72 certified next-panel short sums. -/

@[expose] public section

open scoped BigOperators
open Complex

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

local notation "ℤ[i]" => GaussianInt

set_option maxRecDepth 8192
attribute [local irreducible] chebSeriesDen chebWeightDen

private theorem abs_int_nat (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private theorem gaussian_coord_l1 (a : ℤ[i]) : ‖(a : ℂ)‖ ≤ (chebL1 a : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  rw [← GaussianInt.intCast_re, ← GaussianInt.intCast_im, chebL1, Nat.cast_add, abs_int_nat, abs_int_nat]

private theorem gaussian_div_l1 (a : ℤ[i]) {d : ℕ} :
    ‖(a : ℂ)/d‖ ≤ (chebL1 a : ℝ)/d := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (gaussian_coord_l1 a) (by positivity)

private theorem moment_gauss (r : Bool) (k : Fin 23) :
    FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.momentCenter r ⟨k.val, by omega⟩ =
      (firstMomentNum r k : ℂ) / (10^25 : ℕ) := by
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;> norm_num [firstMomentNum, FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.momentCenter,
    FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.rationalCenter,
    FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.momentScale, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] <;> ring

private theorem cast_model_denominator (a b : ℕ) :
    ((a*b^25 : ℕ) : ℂ) = (a : ℂ)*(b : ℂ)^25 := by
  push_cast
  rfl

private theorem centered_model_gauss (r : Bool) (j : Fin 36) :
    centeredChebMomentModel r j = (chebModelNum r j : ℂ) / chebModelDen := by
  have hs : (chebWeightDen : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_natCast]
    exact Complex.ofReal_ne_zero.mpr weightDen_pos.ne'
  have hd : (chebModelDen : ℂ) = (chebWeightDen : ℂ)*(10 : ℂ)^25 :=
    cast_model_denominator chebWeightDen 10
  rw [centeredChebMomentModel, chebModelNum]
  simp only [map_sum, map_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  rw [moment_gauss, nextWeight, hd]
  field_simp <;> ring

private theorem rational_gauss_center (d : ℕ) (a : ℤ[i]) :
    rationalCenter d (a.re, a.im) = (a : ℂ)/d := by
  rw [GaussianInt.toComplex_def₂]
  apply Complex.ext <;> simp [rationalCenter]

private theorem modelDen_pos : (0 : ℝ) < chebModelDen := by
  have := weightDen_pos
  unfold chebModelDen
  push_cast
  positivity

private theorem budgetDen_pos : (0 : ℝ) < chebBudgetDen := by
  have := modelDen_pos
  unfold chebBudgetDen
  push_cast
  positivity

private theorem div_abs_model_general (a b : ℤ) (m n : ℕ)
    (hm : (0 : ℝ) < m) (hn : (0 : ℝ) < n) :
    |(a : ℝ)/m - (b : ℝ)/n| =
      ((a*n - b*m).natAbs : ℝ) / ((m*n : ℕ) : ℝ) := by
  rw [div_sub_div _ _ hm.ne' hn.ne', abs_div, abs_of_pos (mul_pos hm hn), ← abs_int_nat]
  push_cast
  rw [mul_comm (m : ℝ) (b : ℝ)]

private theorem div_abs_model {a b : ℤ} :
    |(a : ℝ)/chebModelDen - (b : ℝ)/10^21| =
      (((a*10^21 - b*chebModelDen).natAbs : ℕ) : ℝ) / chebBudgetDen := by
  have hd : (((10 : ℕ)^21 : ℕ) : ℝ) = (10^21 : ℝ) := Nat.cast_pow 10 21
  rw [← hd]
  exact div_abs_model_general a b chebModelDen (10^21) modelDen_pos
    (by rw [hd]; positivity)

private theorem midpoint_distance (r : Bool) (j : Fin 36) :
    ‖centeredChebMomentModel r j - expectedSumCenter r j‖ ≤
      (chebModelDistanceNum r j : ℝ)/chebBudgetDen := by
  rw [centered_model_gauss, ← rational_gauss_center]
  have hc : expectedSumCenter r j = rationalCenter (10^21) (targetNum r j) := by
    cases r <;> rfl
  rw [hc]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_eq ?_
  simp only [Complex.sub_re, Complex.sub_im, rationalCenter, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_abs_model, div_abs_model, ← add_div, chebModelDistanceNum]
  push_cast
  rfl

private theorem tail_ratio (r : Bool) (j : Fin 36) :
    691008 * (‖smallExpPoly (nextChebZ r j)‖ *
        ∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff (nextChebZ r j) k‖) ≤
      (chebTailNum r j : ℝ) / (chebSeriesDen : ℝ)^2 := by
  have hP : ‖smallExpPoly (nextChebZ r j)‖ ≤
      (chebL1 (chebPrefactorNum r j) : ℝ) / chebSeriesDen := by
    rw [← chebPrefactor_cast]
    exact gaussian_div_l1 _
  have hC : (∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff (nextChebZ r j) k‖) ≤
      (∑ k ∈ Finset.Ico 23 46, (chebL1 (chebCoeffNum r j k) : ℝ)) / chebSeriesDen := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    rw [← chebCoeff_cast]
    exact gaussian_div_l1 _
  calc
    _ ≤ 691008 * ((chebL1 (chebPrefactorNum r j) : ℝ) / chebSeriesDen *
      ((∑ k ∈ Finset.Ico 23 46, (chebL1 (chebCoeffNum r j k) : ℝ)) / chebSeriesDen)) := by
      gcongr
    _ = _ := by unfold chebTailNum; push_cast; ring

private theorem moment_ratio (r : Bool) (j : Fin 36) :
    ‖exactChebMomentModel r j - centeredChebMomentModel r j‖ ≤
      (chebMomentErrNum r j : ℝ)/(chebWeightDen * 10^17) := by
  have h := moment_uncertainty panelSharedMomentDisks r j
  have hW : (∑ k : Fin 23, ‖nextWeight r j k‖) ≤
      (∑ k : Fin 23, (chebL1 (chebWeightNum r j k) : ℝ))/chebWeightDen := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k hk
    exact gaussian_div_l1 _
  refine (h.trans (mul_le_mul_of_nonneg_left hW (by norm_num))).trans_eq ?_
  unfold chebMomentErrNum
  simp only [Nat.cast_sum]
  ring

private theorem budget_ratio (r : Bool) (j : Fin 36) :
    (chebMomentErrNum r j : ℝ)/(chebWeightDen * 10^17) +
      (chebTailNum r j : ℝ)/(chebSeriesDen : ℝ)^2 +
      (chebModelDistanceNum r j : ℝ)/chebBudgetDen ≤ (9/10^7 : ℝ) := by
  have hB : (chebBudgetNum r j : ℝ)*10^7 ≤ 9*(chebBudgetDen : ℝ) := by
    exact_mod_cast cheb_integer_budget r j
  have hs : (chebBudgetNum r j : ℝ)/(chebBudgetDen : ℝ) ≤ (9/10^7 : ℝ) :=
    (div_le_div_iff₀ budgetDen_pos (by norm_num)).2 hB
  refine le_trans (le_of_eq ?_) hs
  have hS := seriesDen_pos.ne'
  unfold chebBudgetNum chebBudgetDen chebModelDen chebWeightDen
  push_cast
  field_simp
  ring

/-- The two Riemann–Siegel short sums at every second-panel anchor. -/
public theorem next_short_sum_disk (r : Bool) (j : Fin 36) :
    ‖FirstSample.rsSum (phaseAnchor r j) 691008 - expectedSumCenter r j‖ ≤ (1/10^6 : ℝ) := by
  let a := FirstSample.rsSum (phaseAnchor r j) 691008
  let b := exactChebMomentModel r j
  let c := centeredChebMomentModel r j
  let d := expectedSumCenter r j
  have h1 : ‖a-b‖ ≤ (1/10^13 : ℝ) + (chebTailNum r j : ℝ)/(chebSeriesDen : ℝ)^2 :=
    (short_sum_cheb_error r j).trans (add_le_add (le_refl _) (tail_ratio r j))
  have h2 := moment_ratio r j
  have h3 := midpoint_distance r j
  have ht : ‖a-d‖ ≤ ‖a-b‖ + (‖b-c‖ + ‖c-d‖) := by
    rw [show a-d=(a-b)+((b-c)+(c-d)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_add_le _ _))
  exact ht.trans ((add_le_add h1 (add_le_add h2 h3)).trans (by linarith [budget_ratio r j]))

#print axioms next_short_sum_disk

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
