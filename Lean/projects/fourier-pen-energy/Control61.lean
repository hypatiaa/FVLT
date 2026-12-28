import Completion61
open Finset ZMod AddChar Completion61
namespace Control61
variable {p : ℕ} [Fact p.Prime]
theorem flat (k : ZMod p) :
    wilson (fun _ => (1 : ℂ)) k = (if k = 0 then (p : ℂ) else 0) - 1 := by
  have h : ∑ i : ZMod p, stdAddChar (-k * i) = if k = 0 then (p:ℂ) else 0 := by
    split_ifs with t
    · simp [t, map_zero_eq_one, ZMod.card]
    · exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p (neg_ne_zero.mpr t))
  have j := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun i => stdAddChar (-k * i))
  simp only [Equiv.inv_apply] at j
  rw [h] at j
  rw [← sum_erase_add _ _ (mem_univ (0:ZMod p))] at j
  simp only [inv_zero,mul_zero,map_zero_eq_one,neg_mul] at j
  unfold wilson
  simp only [one_mul]
  exact eq_sub_of_add_eq j

theorem completion_cost (w : ZMod p → ℂ) (k : ZMod p)
    (hk : k ≠ 0) (hWeil : ∀ h : ZMod p, h ≠ 0 → ‖kl h k‖ ≤ 2*Real.sqrt p) :
    ‖wilson w k‖ ≤ (p:ℝ)⁻¹ * (‖dft w 0‖ +
        2 * Real.sqrt p * ∑ h ∈ univ.erase (0:ZMod p), ‖dft w h‖) := by
  have e : kl 0 k = -1 := by
    simpa [kl,wilson,hk] using flat k
  rw [complete,norm_mul,norm_inv,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← add_sum_erase _ _ (mem_univ (0:ZMod p)), e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hWeil j (mem_erase.mp hj).1) (norm_nonneg _)
#print axioms flat
#print axioms completion_cost
end Control61
