import Family
import Shared
import Pool
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
theorem separateThirds (x : ℤ)
    (heavy : 3 * W a 0 0 ≤ x) (rest : 9 * W 0 b c ≤ x) :
    6 * W a b c ≤ 5 * x := by
  have := pooled a b c
  omega
theorem separateEnergy (x : ℤ) (hx : 0 ≤ x)
    (heavy : 3 * W a 0 0 ≤ x) (rest : 9 * W 0 b c ≤ x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  apply payPool
  omega
variable {Bill Slot : Type} [Fintype Bill] [Fintype Slot]
theorem noReservedPayment (reserved : Finset Slot)
    (short : Fintype.card Slot < Fintype.card Bill) :
    ¬ ∃ f : Bill → {s : Slot // s ∉ reserved}, Function.Injective f := by
  rintro ⟨f,hf⟩
  have hi : Function.Injective (fun b => (f b).val) := by
    intro u v e
    exact hf (Subtype.ext e)
  exact (not_le.mpr short) (Fintype.card_le_of_injective _ hi)
theorem reserveLoss (n r : ℕ) (hr : r ≤ n) :
    (n-r)^2 + r*(2*n-r) = n^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left, show 2*(r+k)-r = r+2*k by omega]
  ring
#print axioms separateThirds
#print axioms separateEnergy
#print axioms noReservedPayment
#print axioms reserveLoss
end WindCap.Gram
