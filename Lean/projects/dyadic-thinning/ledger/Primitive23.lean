import ActualBand23
open ArithmeticFunction
namespace Disp23
theorem product (a b : ℕ) :
    c (a*b) = if a.Coprime b then c a * c b else 0 := by
  by_cases h : a.Coprime b
  · rw [if_pos h]
    unfold c
    simp only [Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime h]
    split_ifs <;> grind
  · rw [if_neg h]
    have e : ¬ Squarefree (a*b) := fun s => h (Nat.coprime_of_squarefree_mul s)
    simp [c,moebius_eq_zero_of_not_squarefree e]
theorem primitive (g a b : ℕ) (h : a.Coprime b) :
    c (g*a)*c (g*b) = c g ^ 2 * c (a*b) * (if g.Coprime (a*b) then 1 else 0) := by
  simp only [product g a, product g b, product a b, if_pos h, Nat.coprime_mul_iff_right]
  split_ifs <;> grind
theorem canonical (n r : ℕ) (hn : 0 < n) :
    let g := n.gcd (n+r)
    let a := n/g
    let b := (n+r)/g
    c n * c (n+r) = c g ^ 2 * c (a*b) * (if g.Coprime (a*b) then 1 else 0) := by
  have hp := Nat.gcd_pos_of_pos_left (n+r) hn
  have h := Nat.coprime_div_gcd_div_gcd hp
  have e := primitive (n.gcd (n+r)) _ _ h
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left n (n+r)), Nat.mul_div_cancel' (Nat.gcd_dvd_right n (n+r))] at e
  exact e
#print axioms product
#print axioms primitive
#print axioms canonical
end Disp23
