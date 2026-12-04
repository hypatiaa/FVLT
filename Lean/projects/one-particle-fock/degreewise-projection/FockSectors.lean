import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Finite Hilbert blocks for the CRT product labels. Invariance under two
independent slot permutations implies invariance under a simultaneous slot permutation. -/

noncomputable section

namespace FVLT.FockDegreewise

abbrev Block (α β : Type*) (n : ℕ) :=
  EuclideanSpace ℂ ((Fin n → α) × (Fin n → β))

variable (α β : Type*)

/-- The degree-`n` block with simultaneous slot-permutation invariance. -/
def diagonal (n : ℕ) : Submodule ℂ (Block α β n) where
  carrier := {x | ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → α) (b : Fin n → β),
    x (a ∘ σ, b ∘ σ) = x (a, b)}
  zero_mem' := by
    intro σ a b
    rfl
  add_mem' := by
    intro x y hx hy σ a b
    change x (a ∘ σ, b ∘ σ) + y (a ∘ σ, b ∘ σ) = x (a, b) + y (a, b)
    rw [hx σ a b, hy σ a b]
  smul_mem' := by
    intro c x hx σ a b
    change c * x (a ∘ σ, b ∘ σ) = c * x (a, b)
    rw [hx σ a b]

/-- The degree-`n` block with independent slot-permutation invariance. -/
def independent (n : ℕ) : Submodule ℂ (Block α β n) where
  carrier := {x | ∀ (σ τ : Equiv.Perm (Fin n)) (a : Fin n → α) (b : Fin n → β),
    x (a ∘ σ, b ∘ τ) = x (a, b)}
  zero_mem' := by
    intro σ τ a b
    rfl
  add_mem' := by
    intro x y hx hy σ τ a b
    change x (a ∘ σ, b ∘ τ) + y (a ∘ σ, b ∘ τ) = x (a, b) + y (a, b)
    rw [hx σ τ a b, hy σ τ a b]
  smul_mem' := by
    intro c x hx σ τ a b
    change c * x (a ∘ σ, b ∘ τ) = c * x (a, b)
    rw [hx σ τ a b]

theorem independent_le_diagonal (n : ℕ) : independent α β n ≤ diagonal α β n := by
  intro x hx σ a b
  exact hx σ σ a b

theorem independent_eq_top_of_subsingleton (n : ℕ) [Subsingleton (Fin n)] :
    independent α β n = ⊤ := by
  apply top_unique
  intro x _ σ τ a b
  have ha : a ∘ σ = a := funext fun i => congrArg a (Subsingleton.elim (σ i) i)
  have hb : b ∘ τ = b := funext fun i => congrArg b (Subsingleton.elim (τ i) i)
  rw [ha, hb]

theorem independent_eq_top_one : independent α β 1 = ⊤ :=
  independent_eq_top_of_subsingleton α β 1

theorem diagonal_eq_top_one : diagonal α β 1 = ⊤ :=
  top_unique ((independent_eq_top_one α β).symm.le.trans (independent_le_diagonal α β 1))

variable [Fintype α] [Fintype β]

theorem independent_isClosed (n : ℕ) : IsClosed (independent α β n : Set (Block α β n)) :=
  (independent α β n).closed_of_finiteDimensional

theorem diagonal_isClosed (n : ℕ) : IsClosed (diagonal α β n : Set (Block α β n)) :=
  (diagonal α β n).closed_of_finiteDimensional

end FVLT.FockDegreewise
