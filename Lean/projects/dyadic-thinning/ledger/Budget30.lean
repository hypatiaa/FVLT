import Four30
open Finset
namespace Sign30
def stock (n : ℕ) := ∑ i ∈ range n, if (i+1).Coprime 6 then 1 else (0:ℕ)
theorem stockFormula (n : ℕ) :
    stock n = 2*(n/6) + (if n%6 ≥ 1 then 1 else 0) + (if n%6 ≥ 5 then 1 else 0) := by
  induction n with
  | zero => simp [stock]
  | succ n ih =>
    unfold stock at *
    rw [sum_range_succ,ih]
    have e : (n+1).Coprime 6 ↔ (n+1)%6=1 ∨ (n+1)%6=5 := by
      have t : ∀ i : Fin 6, Nat.Coprime i.val 6 ↔ i.val = 1 ∨ i.val = 5 := by decide
      have a := t ⟨(n+1)%6, Nat.mod_lt _ (by decide)⟩
      change ((n+1)%6).Coprime 6 ↔ _ at a
      rw [Nat.coprime_iff_gcd_eq_one,← Nat.gcd_rec, Nat.gcd_comm] at a
      exact a
    simp only [e]
    split_ifs <;> omega

def slots (X b d : ℕ) := stock (X/b) - stock (X/d)
theorem cap (X b d : ℕ) (hb : 0 < b) (hd : b ≤ d) :
    3*b*d*slots X b d ≤ (d-b)*X + 5*b*d := by
  have h : ∀ n, n ≤ 3*stock n + 2 ∧ 3*stock n ≤ n+2 := by
    intro n
    rw [stockFormula]
    split_ifs <;> omega
  have p : 3 * slots X b d + X/d ≤ X/b + 4 := by
    unfold slots
    have : X/d ≤ X/b := Nat.div_le_div_left hd hb
    have l := h (X/d)
    have r := h (X/b)
    omega
  have a := Nat.div_mul_le_self X b
  have z := Nat.mod_add_div X d
  have m := Nat.mod_lt X (hb.trans_le hd)
  have t := Nat.mul_le_mul_left (b*d) p
  have e := Nat.sub_add_cancel hd
  have g : X ≤ d*(X/d)+d := by omega
  nlinarith only [t,Nat.mul_le_mul_right d a,Nat.mul_le_mul_left b g,
    congrArg (fun n : ℕ => n*X) e, Nat.zero_le (b*d)]

def bill (X : ℕ) := 3*slots X 1 2 +
    6*(slots X 11 14 + slots X 23 26 + slots X 19 34 + slots X 31 35)
theorem billCap (X : ℕ) : 100*bill X ≤ 61*X+4500 := by
  unfold bill
  have h1 := cap X 1 2 (by decide) (by decide)
  have h2 := cap X 11 14 (by decide) (by decide)
  have h3 := cap X 23 26 (by decide) (by decide)
  have h4 := cap X 19 34 (by decide) (by decide)
  have h5 := cap X 31 35 (by decide) (by decide)
  norm_num at *
  omega
#print axioms stockFormula
#print axioms cap
#print axioms billCap
end Sign30
