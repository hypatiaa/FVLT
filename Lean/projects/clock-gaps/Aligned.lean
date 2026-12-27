import Bridge
open Finset
namespace Mix
def eligible (a : ℕ) : Prop := 4096 ≤ a ∧ a+6 < 8192 ∧
    a/8 = (a+6)/8 ∧ a%2 = 1 ∧ a%3 ≠ 0
theorem aligned (a : ℕ) :
    eligible a ↔ ∃ k < 512, a = 4097+8*k ∧ (4097+8*k)%3 ≠ 0 := by
  unfold eligible
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩
    refine ⟨a/8-512, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨k,hk,rfl,h⟩
    omega
theorem signedResidual :
    (∑ k ∈ range 512, ((actual k).1 + (actual k).2.1 + (actual k).2.2)) = 7 := by
  have h := congrArg (fun x : ℤ × ℤ × ℤ => x.1 + x.2.1 + x.2.2) Mix.exact
  simpa [Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum] using h
#print axioms signedResidual
#print axioms aligned
end Mix
