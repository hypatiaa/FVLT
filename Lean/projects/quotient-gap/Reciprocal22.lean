import Mathlib

namespace Reciprocal22

theorem nested (N d n e : ℕ) (order : n ≤ d)
    (lo : n * d * e ≤ N) (hi : N < n * (d+1) * e) :
    d * n * e ≤ N ∧ N < d * (n+1) * e := by
  constructor
  · rwa [Nat.mul_comm d n]
  · exact lt_of_lt_of_le hi (Nat.mul_le_mul_right e (by nlinarith))

theorem short_tail (N d n r k e : ℕ) (cap : r ≤ k * (d+1))
    (upper : d * n * r ≤ N) (lower : N < n * (d+1) * e) :
    r < e + k := by
  by_contra! bad
  have h := Nat.mul_le_mul_left (d+1) bad
  have g : (d+1)*e ≤ d*r := by nlinarith
  exact (not_lt_of_ge (le_trans (show n*(d+1)*e ≤ d*n*r by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using Nat.mul_le_mul_left n g) upper)) lower

theorem packet_cap (N d n r k : ℕ) (s : Finset ℕ) (w : ℕ → ℤ)
    (cap : r ≤ k * (d+1)) (upper : d * n * r ≤ N)
    (support : ∀ e ∈ s, e ≤ r ∧ N < n * (d+1) * e)
    (unit : ∀ e ∈ s, |w e| ≤ 1) :
    |∑ e ∈ s, w e| ≤ (k : ℤ) := by
  have sub : s ⊆ Finset.Icc (r+1-k) r := by
    intro e he
    obtain ⟨top, bot⟩ := support e he
    have z := short_tail N d n r k e cap upper bot
    rw [Finset.mem_Icc]
    omega
  have count := Finset.card_le_card sub
  rw [Nat.card_Icc] at count
  calc
    _ ≤ ∑ e ∈ s, |w e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ s, (1:ℤ) := Finset.sum_le_sum unit
    _ = (s.card : ℤ) := by simp
    _ ≤ _ := by omega

end Reciprocal22

#print axioms Reciprocal22.nested
#print axioms Reciprocal22.short_tail
#print axioms Reciprocal22.packet_cap
