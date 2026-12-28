import Mathlib

namespace Anchor22

theorem required (a b t : ℕ) (internal : 4*(b-t)^2 ≤ a^2) :
    (2*b-a+1)/2 ≤ t := by
  have h : 2*(b-t) ≤ a := by
    by_contra! bad
    nlinarith
  omega

theorem budget (rows : Finset ℕ) (a b t : ℕ → ℕ) (capacity : ℕ)
    (inside : ∀ i ∈ rows, 4*(b i-t i)^2 ≤ (a i)^2)
    (once : ∑ i ∈ rows, t i ≤ capacity) :
    ∑ i ∈ rows, (2*b i-a i+1)/2 ≤ capacity := by
  apply le_trans _ once
  exact Finset.sum_le_sum fun i hi => required _ _ _ (inside i hi)

end Anchor22

#print axioms Anchor22.required
#print axioms Anchor22.budget
