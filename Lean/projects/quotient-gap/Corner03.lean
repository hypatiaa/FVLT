import Mathlib
open Finset
namespace Corner03

theorem first_bin (X K d e : ℕ) (hk : 2 ≤ K) (hx : K*K ≤ X)
    (hd : d ≤ K) (he : e ≤ K) :
    (K < d*e ∧ X/(d*e) = 1) ↔ X < 2*d*e := by
  constructor
  · rintro ⟨h, hq⟩
    have := (Nat.div_lt_iff_lt_mul (show 0 < d*e by omega)).mp
      (show X/(d*e) < 2 by omega)
    simpa [mul_assoc] using this
  · intro h
    have h1 : K < d*e := by nlinarith
    have h2 := Nat.mul_le_mul hd he
    have hp : 0 < d*e := by omega
    have hl := (Nat.le_div_iff_mul_le hp).mpr (show 1*(d*e) ≤ X by omega)
    have hu := (Nat.div_lt_iff_lt_mul hp).mpr (show X < 2*(d*e) by nlinarith)
    exact ⟨h1, by omega⟩

def high (X d : ℕ) (w : ℕ → ℤ) : ℤ := if X < 2*d*d then w d else 0
def wing (X d e : ℕ) (w : ℕ → ℤ) : ℤ :=
  if 2*d*d ≤ X ∧ X < 2*d*e then w d * w e else 0

theorem corner_pair (X d e : ℕ) (w : ℕ → ℤ) :
    (if X < 2*d*e then w d * w e else 0) =
    high X d w * high X e w + wing X d e w + wing X e d w := by
  have h : 2*d*e = 2*e*d := by ring
  have h₁ : 2*d*d ≤ 2*d*e ∨ 2*e*e ≤ 2*d*e := by
    rcases le_total d e with hd|hd <;> [left; right] <;> nlinarith
  have h₂ : 2*d*e ≤ 2*d*d ∨ 2*d*e ≤ 2*e*e := by
    rcases le_total d e with hd|hd <;> [right; left] <;> nlinarith
  unfold high wing
  split_ifs <;> first | omega | ring

theorem corner_total (X : ℕ) (s : Finset ℕ) (w : ℕ → ℤ) :
    (∑ d ∈ s, ∑ e ∈ s, if X < 2*d*e then w d * w e else 0) =
    (∑ d ∈ s, high X d w)^2 + 2 * ∑ d ∈ s, ∑ e ∈ s, wing X d e w := by
  simp only [corner_pair, sum_add_distrib]
  have hs : (∑ d ∈ s, high X d w)^2 = ∑ d ∈ s, ∑ e ∈ s, high X d w * high X e w := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  rw [hs]
  rw [sum_comm (f := fun d e => wing X e d w)]
  ring

#print axioms first_bin
#print axioms corner_pair
#print axioms corner_total
end Corner03
