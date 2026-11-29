import Mathlib

open scoped BigOperators

namespace SpacedTail

variable {ι κ : Type*}

private noncomputable def phaseWeight (z : ℂ) : ℂ := star z / (‖z‖ : ℂ)

private theorem phaseWeight_mul (z : ℂ) : phaseWeight z * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, phaseWeight]
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [phaseWeight, div_mul_eq_mul_div, div_eq_iff hn]
  simpa [pow_two] using Complex.conj_mul' z

private theorem norm_phaseWeight (z : ℂ) : ‖phaseWeight z‖ ≤ 1 := by
  simp only [phaseWeight, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

private theorem weighted_gram (T : Finset ι) (N : Finset κ) (v : ι → κ → ℂ)
    (w : ι → ℂ) (hw : ∀ t ∈ T, ‖w t‖ ≤ 1) :
    (∑ n ∈ N, ‖∑ t ∈ T, w t * v t n‖ ^ 2) ≤
      ∑ t ∈ T, ∑ s ∈ T, ‖∑ n ∈ N, v t n * star (v s n)‖ := by
  classical
  let x (n : κ) := ∑ t ∈ T, w t * v t n
  let K (t s : ι) := ∑ n ∈ N, v t n * star (v s n)
  have expand (n : κ) : x n * star (x n) =
      ∑ t ∈ T, ∑ s ∈ T, (w t * star (w s)) * (v t n * star (v s n)) := by
    simp only [x, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hidentity : ((∑ n ∈ N, ‖x n‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ T, ∑ s ∈ T, (w t * star (w s)) * K t s := by
    have hsq (n : κ) : (‖x n‖ : ℂ) ^ 2 = x n * star (x n) :=
      (Complex.mul_conj' _).symm
    push_cast
    simp_rw [hsq, expand]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_comm]
    simp only [K, Finset.mul_sum]
  change (∑ n ∈ N, ‖x n‖ ^ 2) ≤ ∑ t ∈ T, ∑ s ∈ T, ‖K t s‖
  calc
    _ = ‖((∑ n ∈ N, ‖x n‖ ^ 2 : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg (Finset.sum_nonneg fun n _ => sq_nonneg ‖x n‖)).symm
    _ = _ := congrArg norm hidentity
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
      simp only [norm_mul, norm_star]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (hw t ht)).trans (hw s hs))

/-- Finite Halász–Montgomery inequality in its absolute Gram-sum form. -/
theorem finite_amplitude_gram (T : Finset ι) (N : Finset κ) (c : κ → ℂ)
    (v : ι → κ → ℂ) (U : ℝ) (hU : 0 ≤ U)
    (hlarge : ∀ t ∈ T, U ≤ ‖∑ n ∈ N, c n * v t n‖) :
    ((T.card : ℝ) * U) ^ 2 ≤
      (∑ n ∈ N, ‖c n‖ ^ 2) * ∑ t ∈ T, ∑ s ∈ T, ‖∑ n ∈ N, v t n * star (v s n)‖ := by
  classical
  let a (t : ι) := ∑ n ∈ N, c n * v t n
  let w (t : ι) := phaseWeight (a t)
  let x (n : κ) := ∑ t ∈ T, w t * v t n
  have halign : ((∑ t ∈ T, ‖a t‖ : ℝ) : ℂ) = ∑ n ∈ N, c n * x n := by
    push_cast
    simp_rw [← phaseWeight_mul (a _)]
    change ∑ t ∈ T, w t * (∑ n ∈ N, c n * v t n) = _
    simp only [x, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro t _
    ring
  have hamp : (T.card : ℝ) * U ≤ ∑ n ∈ N, ‖c n‖ * ‖x n‖ := calc
    _ = ∑ _ ∈ T, U := by simp
    _ ≤ ∑ t ∈ T, ‖a t‖ := Finset.sum_le_sum hlarge
    _ = ‖((∑ t ∈ T, ‖a t‖ : ℝ) : ℂ)‖ :=
      (Complex.norm_of_nonneg (Finset.sum_nonneg fun t _ => norm_nonneg (a t))).symm
    _ = _ := congrArg norm halign
    _ ≤ _ := by simpa only [norm_mul] using norm_sum_le N (fun n => c n * x n)
  calc
    _ ≤ (∑ n ∈ N, ‖c n‖ * ‖x n‖) ^ 2 := pow_le_pow_left₀ (by positivity) hamp _
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq N (fun n => ‖c n‖) (fun n => ‖x n‖)
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_gram T N v w (fun t _ => norm_phaseWeight _))
      (Finset.sum_nonneg fun n _ => sq_nonneg ‖c n‖)

end SpacedTail
