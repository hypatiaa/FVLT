import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first elimination pivot of Liu's lower-left orbital block `E₁ Dₚ A₂`. -/

namespace LiuOrbitalStep

open scoped BigOperators

def lowerLeftEntry {F : Type*} [CommSemiring F] {n : ℕ}
    (E A : Fin n → Fin n → F) (p : Fin n → F) (i j : Fin n) : F :=
  ∑ a, E i a * p a * A a j

/-- The first column and row recover the first unitriangular factors. The Schur step
removes exactly the first head and leaves the same block formula on the remaining indices. -/
theorem orbital_first_pivot {F : Type*} [Field F] {n : ℕ}
    (E A : Fin (n+1) → Fin (n+1) → F) (p : Fin (n+1) → F)
    (hE00 : E 0 0 = 1) (hA00 : A 0 0 = 1)
    (hEtri : ∀ a : Fin n, E 0 a.succ = 0) (hAtri : ∀ a : Fin n, A a.succ 0 = 0)
    (hp : p 0 ≠ 0) :
    lowerLeftEntry E A p 0 0 = p 0 ∧
      (∀ i, lowerLeftEntry E A p i 0 / p 0 = E i 0) ∧
      (∀ j, lowerLeftEntry E A p 0 j / p 0 = A 0 j) ∧
      ∀ i j : Fin n,
        lowerLeftEntry E A p i.succ j.succ -
          lowerLeftEntry E A p i.succ 0 * lowerLeftEntry E A p 0 j.succ / p 0 =
        lowerLeftEntry (fun a b => E a.succ b.succ) (fun a b => A a.succ b.succ)
          (fun a => p a.succ) i j := by
  have hcol (i : Fin (n+1)) : lowerLeftEntry E A p i 0 = E i 0 * p 0 := by
    simp [lowerLeftEntry, Fin.sum_univ_succ, hA00, hAtri]
  have hrow (j : Fin (n+1)) : lowerLeftEntry E A p 0 j = p 0 * A 0 j := by
    simp [lowerLeftEntry, Fin.sum_univ_succ, hE00, hEtri]
  refine ⟨by rw [hcol, hE00, one_mul], ?_, ?_, ?_⟩
  · intro i
    rw [hcol, mul_div_cancel_right₀ _ hp]
  · intro j
    rw [hrow, mul_comm, mul_div_cancel_right₀ _ hp]
  · intro i j
    rw [hcol, hrow]
    simp only [lowerLeftEntry]
    rw [Fin.sum_univ_succ]
    field_simp
    ring

#print axioms orbital_first_pivot

end LiuOrbitalStep
