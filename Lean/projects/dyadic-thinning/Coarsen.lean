import Diagonal
open Finset
namespace WindCap.Gram
/-- One parent with children i, and blocks j. Iterate for any hierarchy. -/
theorem coarsen {I J : Type} [Fintype I] [Fintype J] (d : I → J → ℝ)
    (h : ∀ i j, 0 ≤ d i j) :
    (∑ i, (∑ j, Real.sqrt (d i j))^2) ≤
    (∑ j, Real.sqrt (∑ i, d i j))^2 := by
  have aux (j k : J) :
      ∑ i, Real.sqrt (d i j) * Real.sqrt (d i k) ≤
      Real.sqrt (∑ i, d i j) * Real.sqrt (∑ i, d i k) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (sum_nonneg fun i _ => h i j),
        Real.sq_sqrt (sum_nonneg fun i _ => h i k)]
    simpa only [Real.sq_sqrt (h _ _)] using
      sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (d i j)) (fun i => Real.sqrt (d i k))
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  exact sum_le_sum fun k _ => aux k j
#print axioms coarsen
end WindCap.Gram
