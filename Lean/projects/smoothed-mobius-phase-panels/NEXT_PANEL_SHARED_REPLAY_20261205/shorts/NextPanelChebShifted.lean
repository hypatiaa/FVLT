module

public import NextPanelChebCos
public import NextPanelChebData

/-! Verify the 23-by-23 integer table for the shifted Chebyshev polynomials. -/

@[expose] public section

open scoped BigOperators
open Complex Polynomial

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open Polynomial.Chebyshev

noncomputable section

def shiftedChebEval (j : ℕ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 23, (shiftCoeff j k : ℂ) * (y/189)^k

private theorem table_zero (j : Fin 22) : shiftCoeff j.val 22 = 0 := by
  fin_cases j <;> decide +kernel

private theorem table_step (j : Fin 21) (k : Fin 23) :
    shiftCoeff (j.val+2) k.val =
      200*(if k.val=0 then 0 else shiftCoeff (j.val+1) (k.val-1)) -
        2*shiftCoeff (j.val+1) k.val - shiftCoeff j.val k.val := by
  fin_cases j <;> fin_cases k <;> decide +kernel

private theorem shifted_index (f : ℕ → ℂ) (y : ℂ) (h : f 22 = 0) :
    (∑ k ∈ Finset.range 23, (if k=0 then 0 else f (k-1))*y^k) =
      y * ∑ k ∈ Finset.range 23, f k*y^k := by
  conv_lhs => rw [show (23 : ℕ)=22+1 by decide, Finset.sum_range_succ']
  rw [if_pos rfl, zero_mul, add_zero]
  conv_rhs => rw [show (23 : ℕ)=22+1 by decide, Finset.sum_range_succ, h, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ]
  ring

private theorem shiftedChebEval_step {j : ℕ} (hj : j < 21) (y : ℂ) :
    shiftedChebEval (j+2) y =
      2*(100*(y/189)-1)*shiftedChebEval (j+1) y - shiftedChebEval j y := by
  have hz : (shiftCoeff (j+1) 22 : ℂ) = 0 := by
    exact_mod_cast table_zero ⟨j+1, by omega⟩
  unfold shiftedChebEval
  calc
    _ = ∑ k ∈ Finset.range 23, (200*(if k=0 then 0 else (shiftCoeff (j+1) (k-1) : ℂ)) *
          (y/189)^k - 2*(shiftCoeff (j+1) k : ℂ)*(y/189)^k -
          (shiftCoeff j k : ℂ)*(y/189)^k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have he := table_step ⟨j,hj⟩ ⟨k,Finset.mem_range.mp hk⟩
      simp only at he
      rw [he, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_ofNat]
      split_ifs <;> push_cast <;> ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [shifted_index (fun i => (shiftCoeff (j+1) i : ℂ)) (y/189) hz]
      ring

/-- This identity is independent of the anchor and checked only once. -/
theorem shiftedChebEval_eq {j : ℕ} (hj : j < 23) (y : ℝ) :
    shiftedChebEval j (y : ℂ) = nextCheb (j : ℤ) (100*(y/189)-1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simp [shiftedChebEval, shiftCoeff, shiftedChebTable, Finset.sum_range_succ, nextCheb, T_zero]
    | succ j =>
      cases j with
      | zero =>
        norm_num [shiftedChebEval, shiftCoeff, shiftedChebTable, Finset.sum_range_succ,
          nextCheb, T_one, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div]
        ring
      | succ j =>
        have hl : j < 21 := by omega
        rw [show j+1+1 = j+2 by omega, shiftedChebEval_step hl]
        rw [ih (j+1) (by omega) (by omega), ih j (by omega) (by omega)]
        push_cast
        simp [nextCheb, T_add_two, Polynomial.eval_mul, Polynomial.eval_sub, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_div]

end
end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
