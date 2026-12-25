import RowFloor
open Finset ArithmeticFunction
namespace StopRule
theorem tightens (B : ℤ) (P N cp cn dp dn : ℕ) (hp : dp ≤ cp) (hn : dn ≤ cn) :
    B - 2*(min cn N : ℕ) ≤ B - 2*(min dn N : ℕ) ∧
    B + 2*(min dp P : ℕ) ≤ B + 2*(min cp P : ℕ) := by omega
theorem coverProduct (l u : ℕ) (A T : Finset ℕ) (a r : ℕ → ℕ)
    (data : ∀ b ∈ T, a b ∈ A ∧ a b * r b = b ∧ l < b ∧ b ≤ u ∧
      1 < r b ∧ (r b).Coprime 6 ∧ 43 ≤ (r b).minFac) :
    ∀ b ∈ T, ¬(r b).Prime → ∃ z ∈ pool l u A, productOf z = b ∧ z.1 = a b := by
  intro b hb comp
  obtain ⟨ha,e,hl,hu,hr,co,hp⟩ := data b hb
  have back : productOf (witness a r b) = b := by
    simp only [productOf,witness,Nat.mul_div_cancel' (Nat.minFac_dvd _)]
    exact e
  refine ⟨witness a r b,enumerated _ _ _ _ ?_,back,rfl⟩
  have prime := Nat.minFac_prime (show r b ≠ 1 by omega)
  have small := Nat.minFac_sq_le_self (show 0 < r b by omega) comp
  unfold candidate
  unfold productOf at back
  rw [back]
  exact ⟨ha,hp,prime,(Nat.le_div_iff_mul_le prime.pos).mpr (by simpa [sq,witness] using small),
    Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)) co,hl,hu⟩
#print axioms tightens
#print axioms coverProduct
end StopRule
namespace VernierFold
theorem classes (n m : ℕ) : phase n = phase m ↔ n%72 = m%72 ∨ n%72 + m%72 = 71 := by
  unfold phase
  omega
#print axioms classes
end VernierFold
