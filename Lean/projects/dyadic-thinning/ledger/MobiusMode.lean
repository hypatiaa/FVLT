import PartialOccupation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
open Finset ArithmeticFunction
namespace PartialOccupation
theorem parity (s : Finset ℕ) :
    (∑ b ∈ s, moebius b) = F (s.filter Squarefree) (fun b => cardFactors b) (-1) := by
  unfold F
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases h : Squarefree b
  · rw [ite_eq_left h, moebius_apply_of_squarefree h]
  · rw [ite_eq_right h, moebius_eq_zero_of_not_squarefree h]
theorem selected (s : Finset ℕ) (v : ℕ → ℤ) :
    (∑ b ∈ s, v b) + (∑ b ∈ s, mode (b/6)*v b) =
    2 * ∑ b ∈ s, if Even (b/6) then v b else 0 := by
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro b _
  unfold mode
  rcases Nat.even_or_odd (b/6) with h | h
  · rw [ite_eq_left h, h.neg_one_pow];ring
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr h), h.neg_one_pow];ring
#print axioms parity
#print axioms selected
end PartialOccupation
