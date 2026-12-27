import Top42
open Finset ZMod
namespace Phase42
variable {L : ℕ} [NeZero L]

def row (L g : ℕ) (s : Finset ℕ) (f : ℕ → ℤ) (r : ZMod L) : ℤ :=
  ∑ u ∈ s with (↑(g*u) : ZMod L) = r, f u

theorem energy (s : Finset ℕ) (g t : ℕ) (hh : g*t < L) (f : ℕ → ℤ) :
    (∑ u ∈ s with g*u/L = g*(u+t)/L, f u)^2 ≤
      (L:ℤ) * ∑ r : ZMod L, (row L g s f r)^2 := by
  let W := fun r : ZMod L => if r.val < L-g*t then (1:ℤ) else 0
  have e : (∑ u ∈ s with g*u/L = g*(u+t)/L, f u) =
      ∑ r : ZMod L, W r * row L g s f r := by
    rw [sum_filter, ← sum_fiberwise s (fun u => (↑(g*u) : ZMod L))]
    apply sum_congr rfl
    intro r _
    unfold row
    rw [mul_sum]
    apply sum_congr rfl
    intro u h
    have he := (mem_filter.mp h).2
    simp only [Nat.mul_add, same _ _ hh, he, W, ite_mul, one_mul, zero_mul]
  rw [e]
  apply (sum_mul_sq_le_sq_mul_sq _ W _).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h : ∀ r ∈ (univ : Finset (ZMod L)), W r ^ 2 ≤ 1 := by
    intro r _
    unfold W
    split <;> norm_num
  simpa [ZMod.card] using sum_le_card_nsmul univ (fun r => W r ^ 2) 1 h
#print axioms energy
end Phase42
