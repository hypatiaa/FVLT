import Prefix47
open Finset
namespace Coupling47
theorem necessary (s : Finset ℕ) (y z : ℕ → ℤ) (B : ℤ)
    (h : (∑ j ∈ s, (y j + z j)^2) ≤ B) :
    ((∑ j ∈ s, y j ^ 2) + ∑ j ∈ s, y j * z j)^2 ≤ (∑ j ∈ s, y j ^ 2)*B := by
  rw [← sum_add_distrib]
  have eq : ∀ j, y j ^ 2 + y j * z j = y j * (y j + z j) := by intro j; ring
  simp_rw [eq]
  exact (sum_mul_sq_le_sq_mul_sq s y (fun j => y j + z j)).trans
    (mul_le_mul_of_nonneg_left h (sum_nonneg fun j _ => sq_nonneg (y j)))
#print axioms necessary
end Coupling47
