import DirectGrid
open Finset
namespace Ledger
-- U is the deficient set of bills, V its near slots.
theorem forcedMismatch {B S : Type} [DecidableEq S] (U : Finset B) (V : Finset S)
    (f : B → S) (inj : Function.Injective f)
    (phaseB : B → Fin 36) (phaseS : S → Fin 36)
    (exit : ∀ b ∈ U, f b ∉ V → phaseB b ≠ phaseS (f b)) :
    U.card - V.card ≤ (U.filter fun b => phaseB b ≠ phaseS (f b)).card := by
  classical
  let P := fun b => phaseB b ≠ phaseS (f b)
  have h : ((U.filter (fun b => ¬ P b)).image f) ⊆ V := by
    intro s hs
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    obtain ⟨hu,hn⟩ := mem_filter.mp hb
    by_contra he
    exact hn (exit b hu he)
  have le := card_le_card h
  rw [card_image_of_injective _ inj] at le
  have eq := card_filter_add_card_filter_not (s := U) P
  change U.card - V.card ≤ (U.filter P).card
  omega
#print axioms forcedMismatch
end Ledger
