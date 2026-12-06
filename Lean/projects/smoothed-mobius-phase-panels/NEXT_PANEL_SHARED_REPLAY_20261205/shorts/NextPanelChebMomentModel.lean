module

public import NextPanelChebCast
public import NextPanelChebShifted

/-! Translate the truncated Chebyshev model into a linear combination of old moments. -/

@[expose] public section

open scoped BigOperators Nat
open Complex

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open FVLT.PhaseAwarePanels.FirstPanel.SharedShorts

noncomputable section

set_option maxRecDepth 8192
attribute [local irreducible] chebSeriesDen
attribute [local irreducible] chebWeightDen chebWeightNum chebPrefactorNum chebCoeffNum
attribute [local irreducible] nextChebZ nextChebCoeff smallExpPoly shiftCoeff

def nextWeight (r : Bool) (j : Fin 36) (k : Fin 23) : ℂ :=
  (chebWeightNum r j k : ℂ) / chebWeightDen

def nextLogPoint (n : ℕ) : ℝ := (4/27 : ℝ) * Real.log n - 1

private theorem nextLogPoint_small {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ 691008) :
    |nextLogPoint n| ≤ 1 := by
  have h := log_index_bound hn hN
  exact abs_le.mpr ⟨by unfold nextLogPoint; linarith [h.1], by unfold nextLogPoint; linarith [h.2]⟩

private theorem cast_mul_sum (p : GaussianInt) (f : Fin 23 → GaussianInt)
    (g : Fin 23 → ℤ) (q : ℕ) :
    ((p * (∑ l : Fin 23, f l * (g l : GaussianInt)) * (q : GaussianInt) : GaussianInt) : ℂ) =
      (p : ℂ) * (∑ l : Fin 23, (f l : ℂ) * (g l : ℂ)) * (q : ℂ) := by
  simp only [map_mul, map_sum, next_gauss_natCast, next_gauss_intCast]

private theorem cast_weight_denominator (d : ℕ) :
    (((d^2*189^22 : ℕ)) : ℂ) = (d : ℂ)^2*(189 : ℂ)^22 := by
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem nextWeight_eq (r : Bool) (j : Fin 36) (k : Fin 23) :
    nextWeight r j k = smallExpPoly (nextChebZ r j) *
      (∑ l : Fin 23, nextChebCoeff (nextChebZ r j) l.val * (shiftCoeff l.val k.val : ℂ)) *
       ((k.val)! : ℂ) / (189 : ℂ)^k.val := by
  have hD : (chebSeriesDen : ℂ) ≠ 0 := by exact_mod_cast seriesDen_pos.ne'
  have hK : k.val ≤ 22 := by omega
  have hpow : (189 : ℂ)^22 = (189 : ℂ)^(22-k.val) * (189 : ℂ)^k.val := by
    rw [← pow_add, Nat.sub_add_cancel hK]
  have hf :
      (∑ l : Fin 23, nextChebCoeff (nextChebZ r j) l.val * (shiftCoeff l.val k.val : ℂ)) =
        (∑ l : Fin 23, (chebCoeffNum r j l.val : ℂ) * (shiftCoeff l.val k.val : ℂ))/chebSeriesDen := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← chebCoeff_cast r j l.val]
    ring
  have hw : nextWeight r j k =
      (chebPrefactorNum r j : ℂ) *
        (∑ l : Fin 23, (chebCoeffNum r j l.val : ℂ) * (shiftCoeff l.val k.val : ℂ)) *
        (((k.val)! : ℂ) * (189 : ℂ)^(22-k.val)) /
        ((chebSeriesDen : ℂ)^2 * (189 : ℂ)^22) := by
    unfold nextWeight chebWeightNum
    rw [cast_mul_sum]
    unfold chebWeightDen
    rw [cast_weight_denominator, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hw, ← chebPrefactor_cast r j, hf]
  rw [hpow]
  field_simp [pow_ne_zero _ (by norm_num : (189 : ℂ) ≠ 0)]

private theorem log_point_shift (n : ℕ) :
    100*(scaledLog n/189)-1 = nextLogPoint n := by
  simp only [scaledLog, logN, nextLogPoint, Enclosure.sfrac_false_div, Nat.cast_ofNat, Nat.cast_one,
    div_one]
  ring

theorem cheb_model_at_integer (r : Bool) (j : Fin 36) (n : ℕ) :
    smallExpPoly (nextChebZ r j) * chebPart (nextChebZ r j) (nextLogPoint n) =
      ∑ k : Fin 23, nextWeight r j k * (((scaledLog n)^k.val : ℝ) : ℂ) / ((k.val)! : ℂ) := by
  have hshift (l : Fin 23) : nextCheb (l.val : ℤ) (nextLogPoint n) =
      shiftedChebEval l.val (scaledLog n : ℂ) := by
    rw [← log_point_shift n]
    exact (shiftedChebEval_eq l.isLt (scaledLog n)).symm
  rw [chebPart, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  simp_rw [hshift, shiftedChebEval, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  simp_rw [show ∀ l : Fin 23,
      smallExpPoly (nextChebZ r j) * (nextChebCoeff (nextChebZ r j) l.val *
          ((shiftCoeff l.val k.val : ℂ) * ((scaledLog n : ℂ)/189)^k.val)) =
        (smallExpPoly (nextChebZ r j) * ((scaledLog n : ℂ)/189)^k.val) *
          (nextChebCoeff (nextChebZ r j) l.val * (shiftCoeff l.val k.val : ℂ)) by
      intro l
      ring]
  rw [← Finset.mul_sum, nextWeight_eq, Complex.ofReal_pow, div_pow]
  have hf : ((k.val)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k.val
  field_simp [pow_ne_zero _ (by norm_num : (189 : ℂ) ≠ 0)]

def exactChebMomentModel (r : Bool) (j : Fin 36) : ℂ :=
  ∑ k : Fin 23, scaledMoment r k.val * nextWeight r j k

def centeredChebMomentModel (r : Bool) (j : Fin 36) : ℂ :=
  ∑ k : Fin 23, FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.momentCenter r ⟨k.val, by omega⟩ *
    nextWeight r j k

theorem cheb_moment_eval (r : Bool) (j : Fin 36) :
    exactChebMomentModel r j =
    ∑ n ∈ Finset.Icc (1 : ℕ) 691008,
      (n : ℂ)^(-ordinate r) * (smallExpPoly (nextChebZ r j) *
        chebPart (nextChebZ r j) (nextLogPoint n)) := by
  unfold exactChebMomentModel scaledMoment
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [cheb_model_at_integer r j n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Complex.ofReal_natCast]
  ring

private theorem rs_term_as_exp {n : ℕ} (hn : 1 ≤ n) (r : Bool) (j : Fin 36) :
    (n : ℂ)^(-phaseAnchor r j) =
      (n : ℂ)^(-ordinate r) * Complex.exp (nextChebZ r j * (1+(nextLogPoint n : ℂ))) := by
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hnp.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hnp.ne'),
    ← Complex.ofReal_log hnp.le, ← Complex.exp_add]
  congr 1
  unfold nextChebZ nextLogPoint
  push_cast
  ring

private theorem base_norm_le {n : ℕ} (hn : 1 ≤ n) (r : Bool) :
    ‖(n : ℂ)^(-ordinate r)‖ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := zero_lt_one.trans_le h1
  have hs : 0 ≤ (ordinate r).re := by cases r <;> norm_num [ordinate,sigma,Enclosure.sfrac_false_div]
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

theorem short_sum_cheb_error (r : Bool) (j : Fin 36) :
    ‖FirstSample.rsSum (phaseAnchor r j) 691008 - exactChebMomentModel r j‖ ≤
      (1/10^13 : ℝ) + 691008 * (‖smallExpPoly (nextChebZ r j)‖ *
        ∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff (nextChebZ r j) k‖) := by
  rw [cheb_moment_eval, FirstSample.rsSum, ← Finset.sum_sub_distrib]
  have herr (n : ℕ) (hn : n ∈ Finset.Icc 1 691008) :
      ‖(n : ℂ)^(-phaseAnchor r j) - (n : ℂ)^(-ordinate r) *
          (smallExpPoly (nextChebZ r j) * chebPart (nextChebZ r j) (nextLogPoint n))‖ ≤
      (1/10^20 : ℝ) + ‖smallExpPoly (nextChebZ r j)‖ *
        ∑ k ∈ Finset.Ico 23 46, ‖nextChebCoeff (nextChebZ r j) k‖ := by
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    rw [rs_term_as_exp ha, ← mul_sub, norm_mul]
    exact (mul_le_mul (base_norm_le ha r) (cheb_point_error (next_cheb_z_small r j)
      (nextLogPoint_small ha hb)) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr).trans ?_)
  norm_num [Nat.card_Icc]

theorem moment_uncertainty
    (h : ∀ (r : Bool) (k : Fin 46),
       ‖scaledMoment r k.val - FVLT.PhaseAwarePanels.FirstPanel.PanelBatch.momentCenter r k‖ ≤ (1/10^17 : ℝ))
    (r : Bool) (j : Fin 36) :
    ‖exactChebMomentModel r j - centeredChebMomentModel r j‖ ≤
      (1/10^17 : ℝ) * ∑ k : Fin 23, ‖nextWeight r j k‖ := by
  rw [exactChebMomentModel, centeredChebMomentModel, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h r ⟨k.val, by omega⟩) (norm_nonneg _)

end
end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
