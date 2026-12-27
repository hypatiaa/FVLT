import Window44
open Finset
namespace Shift44

theorem merge (J : Finset ℕ) (a b : ℕ → ℤ) :
    (2*(J.card:ℤ)) * (∑ i ∈ J, ((a i)^2 + (b i)^2)) =
    (J.card:ℤ) * (∑ i ∈ J, (a i + b i)^2) +
    (J.card:ℤ) * (∑ i ∈ J, (a i - b i)^2) := by
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem scale (L G g J E : ℕ) (hp : 0 < G*g) (hl : G*g ≤ L^4)
    (hw : 8*G*J ≤ L^2) (he : g^2*E ≤ 2*L^5) :
    L*J*E ≤ G*(L^4/(G*g))^2 := by
  let B := L^4/(G*g)
  have hB : L^4 ≤ 2*(G*g)*B := by
    have h1 : 1 ≤ B := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl)
    have h2 := Nat.mul_le_mul_left (G*g) h1
    have h3 : L^4%(G*g)+(G*g)*B = L^4 := Nat.mod_add_div _ _
    have := Nat.mod_lt (L^4) hp
    rw [mul_one] at h2
    rw [mul_assoc]
    omega
  have hg : 0 < g := Nat.pos_of_mul_pos_left hp
  have hG : 0 < G := Nat.pos_of_mul_pos_right hp
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*G*g^2 by positivity)
  calc
    _ = L*(8*G*J)*(g^2*E)/2 := by
      rw [show L*(8*G*J)*(g^2*E) = (4*G*g^2*(L*J*E))*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)]
    _ ≤ L*(L^2)*(2*L^5)/2 := Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul_left L hw) he)
    _ = (L^4)^2 := by
      rw [show L*L^2*(2*L^5) = (L^4)^2*2 by ring, Nat.mul_div_cancel _ (by decide : 0<2)]
    _ ≤ (2*(G*g)*B)^2 := Nat.pow_le_pow_left hB _
    _ = _ := by change _ = 4*G*g^2*(G*B^2); ring
#print axioms merge
#print axioms scale
end Shift44
