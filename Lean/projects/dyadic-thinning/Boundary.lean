import Diagonal
open Finset
namespace WindCap.Gram
theorem emptyTop (k d : ℕ) (lo : 2^k ≤ d) (hi : d ≤ 2^k) :
    ¬ ∃ e : ℕ, d < e ∧ e ≤ 2^k := by omega

theorem collapse (E : ℕ → ℚ) (k : ℕ) (top : E k = 0)
    (pos : ∀ j, 0 ≤ E j)
    (step : ∀ j < k, 5 * E j ≤ 4 * E (j+1)) :
    ∀ j ≤ k, E j = 0 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact top
  | of_succ i hi ih => linarith [pos i, step i hi]

theorem omitEmpty (E : ℕ → ℚ) (k : ℕ) (top : E k = 0) :
    price E (k+1) = 5/4 * price E k := by simp [price, top]

def slack (w : ℕ → ℚ) (t : ℕ) :=
  ((∑ j ∈ range t, w j) - 4 * w t)^2 / 4
theorem exactSlack (w : ℕ → ℚ) (n : ℕ) :
    price (fun j => w j ^ 2) n =
    (∑ j ∈ range n, w j)^2 + price (slack w) n / 5 := by
  induction n with
  | zero => simp [price]
  | succ n ih =>
    rw [price, price, sum_range_succ, ih]
    unfold slack
    ring
#print axioms emptyTop
#print axioms collapse
#print axioms omitEmpty
#print axioms exactSlack
end WindCap.Gram
