import Mathlib
open Finset
namespace Arc41

/-- A unit diagonal action fixing 1 mod q preserves the lifted phase on
the support u = v mod t. The real phase denominator is t*q. -/
theorem phase (t q u v d : ℤ) (h : t ∣ u-v) (k : q ∣ d-1) :
    t*q ∣ (d*u-d*v) - (u-v) := by
  rw [show d*u-d*v-(u-v) = (u-v)*(d-1) by ring]
  exact mul_dvd_mul h k

theorem support (z w c : ℂ) (inv : z*c = w*c) (diff : z ≠ w) : c = 0 :=
  (mul_eq_zero.mp (show (z-w)*c = 0 by rw [sub_mul,inv,sub_self])).resolve_left (sub_ne_zero.mpr diff)

/-- Equal restriction classes of characters have size at most q.
The squared column norms sum to the normalized trace. -/
theorem mass {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq α]
    (group : ι → α) (v : ι → κ → ℂ) (q : ℕ)
    (small : ∀ i, (univ.filter (fun j => group i = group j)).card ≤ q)
    (orth : ∀ i j, group i ≠ group j → (∑ k, v i k * star (v j k)) = 0)
    (tr : (∑ i, ∑ k, ‖v i k‖ ^ 2) ≤ 1) :
    (∑ i, ∑ j, ‖∑ k, v i k * star (v j k)‖) ≤ (q : ℝ) := by
  let f := fun i => ∑ k, ‖v i k‖ ^ 2
  let B := fun i j => if group i = group j then f i else 0
  have h : (∑ i, ∑ j, B i j) ≤ (q:ℝ) := by
    calc
      _ ≤ ∑ i, (q:ℝ)*f i := by
        apply sum_le_sum
        intro i _
        unfold B
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast small i) (by unfold f; positivity)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_of_le_one_right (by positivity) tr
  have e : (∑ i, ∑ j, (B i j + B j i)) ≤ 2 * (q:ℝ) := by
    simp_rw [sum_add_distrib]
    rw [sum_comm (f := fun i j => B j i)]
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2 by norm_num)
  refine le_trans ?_ e
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hij : group i = group j
  · simp only [B, hij, ite_true, f, ← sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖v i k‖ - ‖v j k‖)]
  · rw [orth i j hij]
    simp [B, hij, Ne.symm hij]
#print axioms mass
#print axioms phase
#print axioms support
end Arc41
