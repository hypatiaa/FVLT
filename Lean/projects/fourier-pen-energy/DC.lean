import Mathlib
open Finset
namespace Fibre
-- The five evaluations along one mod-77 fibre, in fifths.
def T (x : Fin 5 → ℝ) (i : Fin 5) := 5 * x i - ∑ j, x j
theorem sum_zero (x : Fin 5 → ℝ) : ∑ i, T x i = 0 := by
  simp [T, sum_sub_distrib, ← mul_sum]
theorem same_projection (x : Fin 5 → ℝ) (c : ℝ) :
    (∀ i, T (fun j => x j + c) i = T x i) ∧
    (∑ i, (x i + c)) = (∑ i, x i) + 5*c := by
  simp [T, sum_add_distrib]
  intro i
  ring
theorem same_iff (x y : Fin 5 → ℝ) :
    (∀ i, T x i = T y i) ↔ ∃ c : ℝ, ∀ i, x i = y i + c := by
  constructor
  · intro h
    refine ⟨((∑ j, x j) - (∑ j, y j))/5, ?_⟩
    intro i
    have hi := h i
    unfold T at hi
    linarith
  · rintro ⟨c,h⟩
    rw [show x = fun i => y i + c from funext h]
    exact (same_projection y c).1
end Fibre
#print axioms Fibre.sum_zero
#print axioms Fibre.same_projection
#print axioms Fibre.same_iff
namespace Fibre
theorem anchor (x : Fin 5 → ℝ) (a : Fin 5) (ha : x a = 0) :
    (∑ j, x j) = -T x a := by simp [T,ha]
theorem aggregate (x : Fin 77 → Fin 5 → ℝ) (a : Fin 77 → Fin 5)
    (h : ∀ r, x r (a r) = 0) :
    (∑ r, ∑ j, x r j) = -(∑ r, T (x r) (a r)) := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun r _ => anchor _ _ (h r)
theorem parityAnchor (b r : ℕ) :
    Even (385*b+r) ∨ Even (385*b+r+77) := by
  simp only [even_iff_two_dvd]
  omega
end Fibre
#print axioms Fibre.aggregate
#print axioms Fibre.parityAnchor
