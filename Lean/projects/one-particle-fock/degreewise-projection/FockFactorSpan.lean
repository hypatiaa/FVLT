import FockSectors

/-! The independently invariant block is the span of products of symmetric
coefficient arrays. The decomposition uses indicator functions of slot orbits. -/

noncomputable section
open scoped BigOperators

namespace FVLT.FockDegreewise

variable {α β : Type*} {n : ℕ}

/-- Symmetry of a single factor's coefficient array. -/
def SymmetricArray (f : (Fin n → α) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (a : Fin n → α), f (a ∘ σ) = f a

def factorProduct (g : (Fin n → α) → ℂ) (h : (Fin n → β) → ℂ) : Block α β n :=
  WithLp.toLp 2 (fun i => g i.1 * h i.2)

def symmetricProducts (α β : Type*) (n : ℕ) : Set (Block α β n) :=
  {x | ∃ (g : (Fin n → α) → ℂ) (h : (Fin n → β) → ℂ),
    SymmetricArray g ∧ SymmetricArray h ∧ x = factorProduct g h}

private def slotOrbit (β : Type*) (n : ℕ) : Setoid (Fin n → β) where
  r a b := ∃ σ : Equiv.Perm (Fin n), a ∘ σ = b
  iseqv := by
    constructor
    · intro a
      exact ⟨Equiv.refl _, rfl⟩
    · rintro a b ⟨σ, rfl⟩
      exact ⟨σ.symm, funext fun i => by simp [Function.comp_def]⟩
    · rintro a b c ⟨σ, rfl⟩ ⟨τ, rfl⟩
      exact ⟨τ.trans σ, rfl⟩

private abbrev orbitClass (b : Fin n → β) : Quotient (slotOrbit β n) :=
  Quotient.mk _ b

private theorem orbitClass_comp (b : Fin n → β) (τ : Equiv.Perm (Fin n)) :
    orbitClass (b ∘ τ) = orbitClass b :=
  (Quotient.sound (show (slotOrbit β n).r b (b ∘ τ) from ⟨τ, rfl⟩)).symm

/-- Every independent-slot invariant array is a finite linear combination of
products of separately symmetric arrays. -/
theorem independent_eq_span_symmetricProducts [Fintype β] :
    independent α β n = Submodule.span ℂ (symmetricProducts α β n) := by
  classical
  apply le_antisymm
  · intro x hx
    let : Fintype (Quotient (slotOrbit β n)) := Fintype.ofSurjective orbitClass (by
      intro q
      exact ⟨q.out, Quotient.out_eq' q⟩)
    let g (q : Quotient (slotOrbit β n)) (a : Fin n → α) := x (a, q.out)
    let h (q : Quotient (slotOrbit β n)) (b : Fin n → β) : ℂ :=
      if orbitClass b = q then 1 else 0
    have hg (q : Quotient (slotOrbit β n)) : SymmetricArray (g q) := by
      intro σ a
      exact hx σ (Equiv.refl _) a q.out
    have hh (q : Quotient (slotOrbit β n)) : SymmetricArray (h q) := by
      intro τ b
      simp [h, orbitClass_comp]
    have hsum : (∑ q, factorProduct (g q) (h q)) = x := by
      ext ⟨a, b⟩
      let eval : Block α β n →ₗ[ℂ] ℂ :=
        { toFun := fun y => y (a, b)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change eval (∑ q, factorProduct (g q) (h q)) = x (a, b)
      rw [map_sum]
      change (∑ q, g q a * h q b) = x (a, b)
      rw [Finset.sum_eq_single (orbitClass b)]
      · obtain ⟨τ, hτ⟩ := Quotient.exact (Quotient.out_eq' (orbitClass b))
        have heq : g (orbitClass b) a = x (a, b) := by
          calc
            g (orbitClass b) a = x (a, (orbitClass b).out ∘ τ) :=
              (hx (Equiv.refl _) τ a (orbitClass b).out).symm
            _ = x (a, b) := congrArg (fun c => x (a, c)) hτ
        simp [h, heq]
      · intro q _ hq
        simp [h, Ne.symm hq]
      · simp
    rw [← hsum]
    exact Submodule.sum_mem _ (fun q _ =>
      Submodule.subset_span ⟨g q, h q, hg q, hh q, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨g, h, hg, hh, rfl⟩ σ τ a b
    change g (a ∘ σ) * h (b ∘ τ) = g a * h b
    rw [hg σ a, hh τ b]

end FVLT.FockDegreewise
