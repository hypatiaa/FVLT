import VernierFold
open Finset
namespace VernierFold
theorem rowClock (h d b N : ℕ) (large : 200 ≤ h) (h1 : h ≤ 20*d) (h2 : 8*d ≤ h)
    (size : h < 2*b) (cap : b ≤ h) (low : 2*h*h ≤ N) (up : N ≤ 2*h*h+4) :
    12 ≤ N/(d*b) ∧ N/(d*b) ≤ 96 ∧ d < b ∧ h/d < b ∧ N/(d*b) < b := by
  have dp : 0 < d := by omega
  have bp : 0 < b := by omega
  have p := Nat.mul_pos dp bp
  have x : 12 ≤ N/(d*b) := by
    apply (Nat.le_div_iff_mul_le p).mpr
    nlinarith [Nat.mul_le_mul h2 cap]
  have y : N/(d*b) < 97 := by
    apply (Nat.div_lt_iff_lt_mul p).mpr
    nlinarith [Nat.mul_le_mul h1 size.le]
  have z : h/d < b := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    nlinarith [Nat.mul_le_mul h1 size.le]
  omega

theorem rowFailure (l h Q U : ℕ) (q : 0 < Q) (half : h ≤ 2*l)
    (R : Finset ℕ) (size : U ≤ h) (wide : 8*Q*Q < h-l)
    (eligible : ∀ b, l < b → b ≤ h → b.Coprime Q →
      b ∈ R ∨ ∃ k : ℕ, 0 < k ∧ k*b ≤ h ∧ k*b ≠ b)
    (near : 2*l ≤ h+1) : U < R.card*R.card := by
  have F := CommonPair.floorCount l h Q q half R eligible
  have hh := Nat.mul_le_mul_left Q (show h/Q ≤ R.card + l/Q + 1 by omega)
  rw [mul_add,mul_add,mul_one] at hh
  have a := Nat.mod_add_div h Q
  have c := Nat.mod_add_div l Q
  have b := Nat.mod_lt h q
  have span : h ≤ l + Q*R.card + 2*Q := by omega
  have w : l+8*Q*Q < h := by omega
  have big : 4*Q < R.card := by
    by_contra! e
    nlinarith [Nat.mul_le_mul_left Q e]
  have hm := Nat.mul_lt_mul_of_pos_right big (show 0 < R.card by omega)
  nlinarith [Nat.mul_le_mul_left Q (show 4 ≤ R.card by omega)]
#print axioms rowClock
#print axioms rowFailure
end VernierFold
