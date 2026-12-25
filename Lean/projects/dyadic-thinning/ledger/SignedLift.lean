import Lift
open Finset
namespace Ledger
variable {I : Type} [Fintype I] [DecidableEq I]
def survivor (p : I → Packet) (g : ℕ → ℕ) (e : Pairing (fold p g))
    (d : ℕ) (i : Fin 36) : ℤ :=
  ∑ t, if e.f t = t then (if g (p t).row = d ∧ (p t).phase = i
      then (p t).value else 0) else 0
theorem signedLift (p : I → Packet) (g : ℕ → ℕ) (e : Pairing (fold p g))
    (blocks : Finset ℕ) (cover : ∀ t, g (p t).row ∈ blocks)
    (selected : Fin 36 → ℤ)
    (h : ∀ i, (∑ d ∈ blocks, survivor p g e d i) + selected i = 0) :
    ∀ i, (∑ t, if (p t).phase = i then (p t).value else 0) + selected i = 0 := by
  intro i
  have eq (d : ℕ) : S (fold p g) d i = survivor p g e d i := by
    rw [pairedZero (fold p g) e]; rfl
  have he := h i
  simp only [← eq, S, fold] at he
  rw [sum_comm] at he
  have one (t : I) : (∑ d ∈ blocks, if g (p t).row = d ∧ (p t).phase = i then (p t).value else 0) = (if (p t).phase = i then (p t).value else 0) := by
    rw [Finset.sum_eq_single_of_mem _ (cover t)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
  refine Eq.trans (congrArg (fun a : ℤ => a + selected i) (Finset.sum_congr rfl ?_)) he
  intro t _
  exact (one t).symm
theorem separation420013 :
  (1549932 : ℕ) ≤ 20901731 ∧ 20901731 < 23877612 ∧
  24004268 - 1549932 = 22454336 ∧ 24004268 - 20901731 = 3102537 := by decide
#print axioms signedLift
#print axioms separation420013
end Ledger
