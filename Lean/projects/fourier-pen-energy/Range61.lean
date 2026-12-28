import Mathlib
namespace Range61
open Finset
variable {ι : Type*}
theorem anchored_by_range (s : Finset ι) (f g : ι → ℤ)
    (hg : ∀ i ∈ s, -1 ≤ g i ∧ g i ≤ 1)
    (lo : ∃ i ∈ s, f i = -1) (hi : ∃ i ∈ s, f i = 1)
    (hd : ∀ i ∈ s, ∀ j ∈ s, f i - f j = g i - g j) :
    ∀ i ∈ s, f i = g i := by
  obtain ⟨a, ha, hfa⟩ := lo
  obtain ⟨b, hb, hfb⟩ := hi
  intro i h
  have h₁ := (hg a ha).1
  have h₂ := (hg b hb).2
  have h₃ := hd i h a ha
  have h₄ := hd i h b hb
  omega
end Range61
#print axioms Range61.anchored_by_range
