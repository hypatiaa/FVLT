import Support47
open Finset
namespace Pair47
def upper (s : Finset ℕ) (f : ℕ → ℤ) :=
  ∑ x ∈ s, ∑ y ∈ s, if x < y then f x * f y else 0

theorem expand (s : Finset ℕ) (f : ℕ → ℤ) :
    (∑ x ∈ s, f x)^2 = (∑ x ∈ s, (f x)^2) + 2*upper s f := by
  have flip : upper s f = ∑ x ∈ s, ∑ y ∈ s, if y < x then f x * f y else 0 := by
    unfold upper
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm]
  rw [sq,sum_mul,two_mul,flip]
  conv_rhs => rhs; rhs; rw [← flip]
  rw [upper, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  rw [mul_sum,← sum_add_distrib]
  have diag : (f x)^2 = ∑ y ∈ s, if x = y then f x * f y else 0 := by simp [hx,sq]
  rw [diag,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split_ifs <;> omega

theorem counted (B : Finset ℕ) (s : ℕ → Finset ℕ) (f : ℕ → ℤ)
    (unit : ∀ i ∈ B, ∀ x ∈ s i, (f x)^2 = 1) :
    (∑ i ∈ B, (∑ x ∈ s i, f x)^2) =
    (∑ i ∈ B, ((s i).card : ℤ)) + 2 * ∑ i ∈ B, upper (s i) f := by
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [expand, sum_congr rfl (unit i hi)]
  simp
#print axioms counted
end Pair47
