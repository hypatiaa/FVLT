import Ledger
open Finset
namespace Ledger
variable {I : Type} [Fintype I] [DecidableEq I]
def fold (p : I → Packet) (g : ℕ → ℕ) (t : I) : Packet :=
  {p t with row := g (p t).row}
theorem preserve (p : I → Packet) (g : ℕ → ℕ) (e : Pairing (fold p g))
    (other : ℕ → Fin 36 → ℤ) (d : ℕ) (i : Fin 36) :
    S (fold p g) d i + other d i =
    (∑ t, if e.f t = t then (if g (p t).row = d ∧ (p t).phase = i
      then (p t).value else 0) else 0) + other d i := by
  rw [pairedZero (fold p g) e]
  rfl
theorem rowLoss (a b : ℤ) :
    (a + 33)^2 + (b - 33)^2 - (a^2+b^2) = 66*(a-b+33) := by ring
theorem exampleLoss : (33 : ℤ) + (-33) = 0 ∧
    (33 : ℤ)^2 + (-33)^2 = 2178 ∧ (4 : ℕ)*1^2 + 4*1^2 = 8 := by decide
theorem cannotLift {Bill Slot : Type} [Fintype Bill] [Fintype Slot]
    (short : Fintype.card Slot < Fintype.card Bill)
    (allowed : Bill → Slot → Prop) :
    ¬ ∃ f : Bill → Slot, Function.Injective f ∧ ∀ b, allowed b (f b) := by
  rintro ⟨f,h,_⟩
  exact (not_le.mpr short) (Fintype.card_le_of_injective f h)
#print axioms preserve
#print axioms rowLoss
#print axioms exampleLoss
#print axioms cannotLift
end Ledger
