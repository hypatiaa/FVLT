import BlockGrid
open Finset
namespace PacketParity
def sign (s : Finset ℕ) : ℤ := (-1 : ℤ)^s.card
theorem editSign (s t : Finset ℕ) :
    sign s * sign t = (-1 : ℤ)^((s \ t).card + (t \ s).card) := by
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at b
  unfold sign
  rw [← pow_add, show s.card+t.card = ((s \ t).card+(t \ s).card)+2*(s ∩ t).card by omega,
      pow_add, pow_mul]
  norm_num
theorem oddEdit (s t : Finset ℕ) (k : ℕ)
    (h : (s \ t).card + (t \ s).card = 2*k+1) :
    sign s * sign t = -1 := by
  rw [editSign, h, pow_succ, pow_mul]; norm_num
theorem three (s t : Finset ℕ) (le : t.card ≤ s.card)
    (h : (s \ t).card + (t \ s).card = 3) :
    ((s \ t).card = 3 ∧ (t \ s).card = 0) ∨
    ((s \ t).card = 2 ∧ (t \ s).card = 1) := by
  have a := card_sdiff_add_card_inter s t
  have b := card_sdiff_add_card_inter t s
  rw [inter_comm t s] at b
  omega
theorem ratio (d e a b c : ℕ) (ha : 5 ≤ a) (hb : 7 ≤ b) (hc : 11 ≤ c)
    (small : d < 385*e) : d ≠ a*b*c*e := by
  have h := Nat.mul_le_mul_right e (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
  omega
theorem packetProduct (u v a b : ℤ) (flip : u*v = -1) :
    (u*a)*(v*b) = -(a*b) := by
  calc
    _ = (u*v)*(a*b) := by ring
    _ = _ := by rw [flip];ring
theorem sameSign : (1 : ℤ)*(-1) = -1 ∧ (1*33)*((-1)*(-17)) > (0:ℤ) := by decide
#print axioms editSign
#print axioms oddEdit
#print axioms three
#print axioms ratio
#print axioms packetProduct
#print axioms sameSign
end PacketParity
