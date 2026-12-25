import Shared
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
theorem diagonal (m : ℕ) (cap : ℕ → Fin n → ℤ)
    (pos : ∀ r j, 0 ≤ cap r j)
    (h : ∀ r j, part a b c m r j j ≤ cap r j ^ 2) :
    P a b c m ≤ ∑ r ∈ range m, (∑ j, cap r j)^2 := by
  have f (r : ℕ) (j k : Fin n) :
      max (part a b c m r j k) 0 ≤ cap r j * cap r k := by
    let w := fun (j : Fin n) (i : Fin 36) =>
      if i.val % m = r then signed a b c i j else 0
    have e (s t : Fin n) : part a b c m r s t = ∑ i, w s i * w t i := by
      apply sum_congr rfl
      intro i _
      unfold w
      split <;> simp
    have bnd (s : Fin n) : ∑ i, w s i ^ 2 ≤ cap r s ^ 2 := by
      simpa only [e, sq] using h r s
    apply max_le _ (mul_nonneg (pos r j) (pos r k))
    rw [e]
    apply le_of_sq_le_sq _ (mul_nonneg (pos r j) (pos r k))
    rw [mul_pow]
    exact (sum_mul_sq_le_sq_mul_sq univ (w j) (w k)).trans
      (mul_le_mul (bnd j) (bnd k) (by positivity) (by positivity))
  unfold P cost
  conv_lhs =>
    arg 2
    ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  rw [sq, sum_mul]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  exact sum_le_sum fun k _ => f r j k
def price (e : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | t+1 => 5 * e t + 5/4 * price e t
theorem geometric (w : ℕ → ℚ) (n : ℕ) :
    (∑ j ∈ range n, w j)^2 ≤ price (fun j => w j ^ 2) n := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [sum_range_succ, price]
    nlinarith [sq_nonneg ((∑ j ∈ range n, w j) - 4 * w n)]
#print axioms diagonal
#print axioms geometric
end WindCap.Gram
