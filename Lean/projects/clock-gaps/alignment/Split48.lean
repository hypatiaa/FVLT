import Cell48
open Finset
namespace Split48
-- Within each small signature index i, p and n count rows of each sign.
-- h is the sum of squares of refined class sizes.
theorem book (s : Finset ℕ) (p n h : ℕ → ℤ) :
    (∑ i ∈ s, ((p i - n i)^2 - h i)) =
    (∑ i ∈ s, (p i ^ 2 + n i ^ 2 - h i)) - 2 * ∑ i ∈ s, p i * n i := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
-- Multiplying endpoint signs by the parity of their small-prime count
-- changes the projection but leaves both within-signature energies alone.
theorem invariant (s : Finset ℕ) (a k : ℕ → ℤ) (u : ∀ i ∈ s, k i ^ 2 = 1) :
    (∑ i ∈ s, (k i * a i)^2) = ∑ i ∈ s, a i ^ 2 := by
  exact sum_congr rfl fun i hi => by rw [mul_pow, u i hi, one_mul]
theorem failure (s : Finset ℕ) (y z : ℕ → ℤ) :
    (∑ i ∈ s, y i * (-z i)) = -(∑ i ∈ s, y i * z i) ∧
    ((∑ i ∈ s, (y i + z i)^2) < ∑ i ∈ s, y i ^ 2 ↔
      2 * (∑ i ∈ s, y i * z i) < -(∑ i ∈ s, z i ^ 2)) := by
  constructor
  · simp [sum_neg_distrib]
  · have e : (∑ i ∈ s, (y i + z i)^2) = (∑ i ∈ s, y i ^ 2) +
        2 * (∑ i ∈ s, y i * z i) + (∑ i ∈ s, z i ^ 2) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    omega
#print axioms book
#print axioms invariant
#print axioms failure
end Split48
