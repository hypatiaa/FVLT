import ErgoIntegrated

/-!
# The `x = 7`, `h = 2`, `n = 3` signed-chain counterexample

The three vectors below are the exact values tabulated in
`CHAIN_CORRELATION.md` and proved in `ChainWitness.lean`:
`K = (1,2,4)`, the three `A` coefficients, and the three `L` values.
-/

noncomputable section

namespace FVLT.ErgoBounds

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def a7 : ℕ → ℝ
  | 0 => -25 / 72
  | 1 => -4397 / 12240
  | 2 => -700296923 / 1694579040
  | _ => 0

def l7 : ℕ → ℝ
  | 0 => 8 / 15
  | 1 => 1492 / 1155
  | 2 => 1311236 / 596505
  | _ => 0

def k7 : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 0

lemma counterexample_Q : dot 3 k7 k7 = 21 := by
  norm_num [dot, Finset.sum_range_succ, k7]

lemma counterexample_E : dot 3 a7 a7 = 402399343425716591 / 957199374269107200 := by
  norm_num [dot, Finset.sum_range_succ, a7]

lemma counterexample_AK : dot 3 a7 k7 = -67751137 / 24920280 := by
  norm_num [dot, Finset.sum_range_succ, a7, k7]

lemma counterexample_LK : dot 3 l7 k7 = 11163712 / 937365 := by
  norm_num [dot, Finset.sum_range_succ, l7, k7]

lemma counterexample_AL : dot 3 a7 l7 = -43736513506117 / 28078468618200 := by
  norm_num [dot, Finset.sum_range_succ, a7, l7]

lemma counterexample_LL : dot 3 l7 l7 = 97376683777312 / 14351334672675 := by
  norm_num [dot, Finset.sum_range_succ, l7]

lemma counterexample_S :
    dot 3 a7 (fun t => l7 t - k7 t) = 24450628503341 / 21058851463650 := by
  norm_num [dot, Finset.sum_range_succ, a7, l7, k7]

lemma counterexample_residual :
    signedResidual 3 a7 l7 k7 = -131723431927501 / 397109770457400 := by
  norm_num [signedResidual, dot, Finset.sum_range_succ, a7, l7, k7]

lemma counterexample_amplitude :
    amplitude 3 a7 l7 k7 = 11781719470889 / 10011170683800 := by
  rw [amplitude, counterexample_AK, counterexample_LK, counterexample_Q]
  norm_num

lemma counterexample_detA :
    det 3 a7 k7 = 4125997240218381377 / 2871598122807321600 := by
  rw [det, counterexample_E, counterexample_AK, counterexample_Q]
  norm_num

lemma counterexample_detL :
    det 3 l7 k7 = 159635786528 / 246022880103 := by
  rw [det, counterexample_LL, counterexample_LK, counterexample_Q]
  norm_num

lemma counterexample_Q_pos : 0 < dot 3 k7 k7 := by
  rw [counterexample_Q]
  norm_num

lemma counterexample_E_pos : 0 < dot 3 a7 a7 := by
  rw [counterexample_E]
  norm_num

lemma counterexample_bounds :
    dot 3 a7 (fun t => l7 t - k7 t) ≤ signedUpper 3 a7 l7 k7 ∧
      dot 3 a7 (fun t => l7 t - k7 t) ≤ cauchyUpper 3 a7 l7 k7 := by
  exact ⟨signed_upper 3 a7 l7 k7 counterexample_Q_pos, cauchy_upper 3 a7 l7 k7⟩

/-- The actual signed chain quantity exceeds both `E/8` and `2E`. -/
lemma counterexample_fails_budget :
    dot 3 a7 a7 / 8 < dot 3 a7 (fun t => l7 t - k7 t) ∧
      2 * dot 3 a7 a7 < dot 3 a7 (fun t => l7 t - k7 t) ∧
      dot 3 a7 (fun t => l7 t - k7 t) < 3 * dot 3 a7 a7 := by
  rw [counterexample_E, counterexample_S]
  norm_num

/-- The signed residual is negative; the positive amplitude term is larger. -/
lemma counterexample_signed_residual_negative :
    signedResidual 3 a7 l7 k7 < 0 ∧ 0 < amplitude 3 a7 l7 k7 := by
  rw [counterexample_residual, counterexample_amplitude]
  norm_num

/-- Neither common-term upper estimate certifies the proposed `E/8` budget. -/
lemma counterexample_upper_bounds_do_not_certify_budget :
    dot 3 a7 a7 / 8 < signedUpper 3 a7 l7 k7 ∧
      dot 3 a7 a7 / 8 < cauchyUpper 3 a7 l7 k7 ∧
      dot 3 a7 a7 / 8 <
        Real.sqrt (dot 3 a7 a7 *
          dot 3 (fun t => l7 t - k7 t) (fun t => l7 t - k7 t)) := by
  have hQ := counterexample_Q_pos
  have hE := counterexample_E_pos
  have hS : dot 3 a7 (fun t => l7 t - k7 t) =
      24450628503341 / 21058851463650 := counterexample_S
  have hbudget : dot 3 a7 a7 / 8 < dot 3 a7 (fun t => l7 t - k7 t) :=
    counterexample_fails_budget.1
  have hSpos : 0 < dot 3 a7 (fun t => l7 t - k7 t) := by
    rw [hS]
    norm_num
  have hdirect := direct_trivial_bound 3 a7 l7 k7
  have hdirect' : dot 3 a7 a7 / 8 <
      Real.sqrt (dot 3 a7 a7 *
        dot 3 (fun t => l7 t - k7 t) (fun t => l7 t - k7 t)) := by
    have habs := le_abs_self (dot 3 a7 (fun t => l7 t - k7 t))
    linarith
  have hAmp : 2 * dot 3 a7 a7 < amplitude 3 a7 l7 k7 := by
    rw [counterexample_E, counterexample_amplitude]
    norm_num
  have hcost : 0 ≤ Real.sqrt (det 3 a7 k7 * det 3 l7 k7) / dot 3 k7 k7 := by
    apply div_nonneg (Real.sqrt_nonneg _)
    exact le_of_lt hQ
  have hsigned : dot 3 a7 a7 / 8 < signedUpper 3 a7 l7 k7 := by
    rw [signedUpper_eq_amplitude 3 a7 l7 k7 hQ]
    have h2E : 0 < 2 * dot 3 a7 a7 := by positivity
    linarith
  have hAK : 2 * dot 3 a7 a7 < -dot 3 a7 k7 := by
    rw [counterexample_E, counterexample_AK]
    norm_num
  have hcauchyLower : -dot 3 a7 k7 ≤ cauchyUpper 3 a7 l7 k7 := by
    unfold cauchyUpper
    have hsqrt := Real.sqrt_nonneg (dot 3 a7 a7 * dot 3 l7 l7)
    linarith
  have hcauchy : dot 3 a7 a7 / 8 < cauchyUpper 3 a7 l7 k7 := by
    have h2E : 0 < 2 * dot 3 a7 a7 := by positivity
    linarith
  exact ⟨hsigned, hcauchy, hdirect'⟩

end FVLT.ErgoBounds
