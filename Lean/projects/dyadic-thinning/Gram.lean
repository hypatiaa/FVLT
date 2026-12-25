import Family
open Finset
namespace WindCap.Gram
variable {n : ℕ}
open WindCap.Family
def signed (a b c : Blocks n) (i : Fin 36) (j : Fin n) := a i j + b i j + c i j
def entry (a b c : Blocks n) (j k : Fin n) := ∑ i, signed a b c i j * signed a b c i k
theorem identity (a b c : Blocks n) :
    (∑ i, (total a i + total b i + total c i)^2) = ∑ j, ∑ k, entry a b c j k := by
  unfold entry
  conv_rhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm (f := fun j i => ∑ k, signed a b c i j * signed a b c i k)]
  simp only [← mul_sum, ← sum_mul, signed, sum_add_distrib, total, sq]
theorem positiveBudget (a b c : Blocks n) (x : ℤ)
    (h : (∑ j, ∑ k, max (entry a b c j k) 0) ≤ x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  rw [identity]
  exact le_trans (sum_le_sum fun j _ => sum_le_sum fun k _ => le_max_left _ _) h
#print axioms identity
#print axioms positiveBudget
end WindCap.Gram
