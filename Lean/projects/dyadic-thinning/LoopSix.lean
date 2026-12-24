import DenseCut
open Finset
namespace WindCap.LoopSix
variable {D J : Type} [DecidableEq J]
theorem tagged (s : Finset D) (f : D → J) (inj : Function.Injective f)
    (source : D → Space) (stored : J → Space)
    (tag : ∀ i ∈ s, stored (f i) = source i) :
    ∑ j ∈ s.image f, stored j = ∑ i ∈ s, source i := by
  rw [sum_image inj.injOn]
  exact sum_congr rfl tag
theorem capacity (s : Finset D) (f : D → J) (inj : Function.Injective f)
    (slots : Finset J) (legal : ∀ i ∈ s, f i ∈ slots) :
    s.card ≤ slots.card := by
  have h : s.image f ⊆ slots := image_subset_iff.mpr legal
  simpa [card_image_of_injective _ inj] using card_le_card h
theorem minimum (same cross : ℕ) (enough : 9987620 ≤ same + cross)
    (cap : same ≤ 9984889) : 2731 ≤ cross := by omega
theorem loop (d j : ℕ) (hd : d % 6 = 1) (hj : j % 6 = 5) :
    (d+j)%6 = 0 ∧ d%6 ≠ j%6 := by omega
theorem different : (298483+10007)%6 = 0 ∧ idx 2 ≠ idx 284 := by
  decide
theorem reflected (q r : ℕ) (h : q%72 + r%72 = 71) :
    idx q = idx r := by
  apply Fin.ext
  simp only [idx]
  omega
#print axioms tagged
#print axioms capacity
#print axioms minimum
#print axioms loop
#print axioms different
#print axioms reflected
end WindCap.LoopSix
