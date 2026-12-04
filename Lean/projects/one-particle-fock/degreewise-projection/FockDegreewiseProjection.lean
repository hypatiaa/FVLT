import FockSectors
import FockHilbertProjection
import FockFactorSpan
import DualCRT

/-! The completed symmetric Fock projection for the dual CRT labels. -/

noncomputable section

namespace FVLT.FockDegreewise

variable (α β : Type*) [Fintype α] [Fintype β]

abbrev Ambient := lp (Block α β) 2

/-- The square-summable simultaneous invariant states. -/
def source : Submodule ℂ (Ambient α β) :=
  FockHilbert.sector (H := Block α β) (diagonal α β)

/-- The square-summable independent invariant states. -/
def target : Submodule ℂ (Ambient α β) :=
  FockHilbert.sector (H := Block α β) (independent α β)

theorem target_le_source : target α β ≤ source α β :=
  fun _ hx r => independent_le_diagonal α β r (hx r)

instance blockCompleteDiagonal (r : ℕ) : CompleteSpace (diagonal α β r) :=
  (diagonal_isClosed α β r).completeSpace_coe

instance blockCompleteIndependent (r : ℕ) : CompleteSpace (independent α β r) :=
  (independent_isClosed α β r).completeSpace_coe

abbrev Fock := ↥(source α β)

instance fockCompleteSpace : CompleteSpace (Fock α β) :=
  FockHilbert.sectorCompleteSpace (H := Block α β) (diagonal α β)

instance targetCompleteSpace : CompleteSpace (target α β) :=
  FockHilbert.sectorCompleteSpace (H := Block α β) (independent α β)

/-- The relative equal-degree sector inside the completed Fock space. -/
def equalDegreeSector : Submodule ℂ (Fock α β) :=
  (target α β).comap (source α β).subtype

private def ambientProjection : Ambient α β →L[ℂ] Ambient α β :=
  FockHilbert.projection (H := Block α β) (independent α β)

private theorem ambientProjection_mem (x : Ambient α β) :
    ambientProjection α β x ∈ target α β :=
  (target α β).starProjection_apply_mem x

/-- Orthogonal projection of simultaneous states onto the independent sector,
defined by restricting the ambient projection. -/
def completedProjection : Fock α β →L[ℂ] Fock α β :=
  ((ambientProjection α β).comp (source α β).subtypeL).codRestrict (source α β)
    (fun x => target_le_source α β (ambientProjection_mem α β x))

theorem completedProjection_apply (x : Fock α β) (r : ℕ) :
    (completedProjection α β x : Ambient α β) r =
      (independent α β r).starProjection ((x : Ambient α β) r) :=
  FockHilbert.projection_apply (H := Block α β) (independent α β) x r

theorem completedProjection_norm_le : ‖completedProjection α β‖ ≤ 1 := by
  refine (completedProjection α β).opNorm_le_bound zero_le_one fun x => ?_
  change ‖ambientProjection α β (x : Ambient α β)‖ ≤ 1 * ‖(x : Ambient α β)‖
  exact (ambientProjection α β).le_of_opNorm_le
    (FockHilbert.projection_norm_le (H := Block α β) (independent α β)) x

/-- Truncating the particle-number sum cannot increase the resulting error. -/
theorem completedProjection_error_le (x y : Fock α β) :
    ‖completedProjection α β x - completedProjection α β y‖ ≤ ‖x - y‖ := by
  simpa only [map_sub, one_mul] using
    (completedProjection α β).le_of_opNorm_le (completedProjection_norm_le α β) (x - y)

theorem completedProjection_fixed_iff (x : Fock α β) :
    completedProjection α β x = x ↔ x ∈ equalDegreeSector α β := by
  change completedProjection α β x = x ↔ (x : Ambient α β) ∈ target α β
  exact Subtype.ext_iff.trans ((target α β).starProjection_eq_self_iff)

theorem completedProjection_range :
    (completedProjection α β).toLinearMap.range = equalDegreeSector α β := by
  ext x
  change (∃ y, completedProjection α β y = x) ↔ (x : Ambient α β) ∈ target α β
  constructor
  · rintro ⟨y, rfl⟩
    exact ambientProjection_mem α β y
  · intro hx
    exact ⟨x, (completedProjection_fixed_iff α β x).mpr hx⟩

/-- Every block in the range is a linear combination of separately symmetric products. -/
theorem completedProjection_range_iff (x : Fock α β) :
    x ∈ (completedProjection α β).toLinearMap.range ↔
      ∀ r, (x : Ambient α β) r ∈ Submodule.span ℂ (symmetricProducts α β r) := by
  rw [completedProjection_range]
  change (∀ r, (x : Ambient α β) r ∈ independent α β r) ↔ _
  simp only [independent_eq_span_symmetricProducts]

theorem completedProjection_idempotent (x : Fock α β) :
    completedProjection α β (completedProjection α β x) = completedProjection α β x :=
  (completedProjection_fixed_iff α β _).2 (ambientProjection_mem α β x)

theorem completedProjection_selfAdjoint (x y : Fock α β) :
    inner ℂ (completedProjection α β x) y = inner ℂ x (completedProjection α β y) :=
  FockHilbert.projection_inner_selfAdjoint (H := Block α β) (independent α β) x y

theorem completedProjection_one (x : Fock α β) :
    (completedProjection α β x : Ambient α β) 1 = (x : Ambient α β) 1 := by
  rw [completedProjection_apply, Submodule.starProjection_eq_self_iff, independent_eq_top_one]
  trivial

end FVLT.FockDegreewise

namespace FVLT.DualCRT

abbrev Primitive (n : ℕ) := {k : ZMod n // k.val.Coprime n}

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- Restrict the dual CRT bijection to pairs of primitive frequencies. -/
def primitiveEquiv (h : m.Coprime n) : Primitive m × Primitive n ≃ Primitive (m * n) :=
  Equiv.ofBijective (fun p => ⟨dualBin p.1 p.2,
    (primitive_dualBin h p.1 p.2).2 ⟨p.1.property, p.2.property⟩⟩) (by
      constructor
      · intro p q he
        have he' : dualEquiv h (p.1.val, p.2.val) = dualEquiv h (q.1.val, q.2.val) := by
          simpa only [dualEquiv_apply] using congrArg Subtype.val he
        have hp := (dualEquiv h).injective he'
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
      · intro k
        obtain ⟨⟨i, j⟩, hk⟩ := (dualEquiv h).surjective k.val
        rw [dualEquiv_apply] at hk
        have ht : (dualBin i j).val.Coprime (m * n) := hk ▸ k.property
        obtain ⟨hi, hj⟩ := (primitive_dualBin h i j).1 ht
        exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), Subtype.ext hk⟩)

theorem primitiveEquiv_val (h : m.Coprime n) (p : Primitive m × Primitive n) :
    (primitiveEquiv h p).val = dualBin p.1 p.2 := rfl

/-- Grade by grade, the dual CRT address map commutes with slot permutations. -/
def primitiveTupleEquiv (h : m.Coprime n) (r : ℕ) :
    ((Fin r → Primitive m) × (Fin r → Primitive n)) ≃ (Fin r → Primitive (m * n)) where
  toFun p i := primitiveEquiv h (p.1 i, p.2 i)
  invFun u := (fun i => ((primitiveEquiv h).symm (u i)).1,
    fun i => ((primitiveEquiv h).symm (u i)).2)
  left_inv p := by ext <;> simp
  right_inv u := by funext i; simp

theorem primitiveTupleEquiv_slot (h : m.Coprime n) (r : ℕ)
    (p : (Fin r → Primitive m) × (Fin r → Primitive n)) (σ : Equiv.Perm (Fin r)) :
    primitiveTupleEquiv h r (p.1 ∘ σ, p.2 ∘ σ) = primitiveTupleEquiv h r p ∘ σ := rfl

end FVLT.DualCRT

#print axioms FVLT.FockDegreewise.completedProjection_apply
#print axioms FVLT.FockDegreewise.completedProjection_norm_le
#print axioms FVLT.FockDegreewise.completedProjection_error_le
#print axioms FVLT.FockDegreewise.completedProjection_range
#print axioms FVLT.FockDegreewise.completedProjection_range_iff
#print axioms FVLT.FockDegreewise.completedProjection_idempotent
#print axioms FVLT.FockDegreewise.completedProjection_selfAdjoint
#print axioms FVLT.FockDegreewise.completedProjection_one
#print axioms FVLT.DualCRT.primitiveTupleEquiv_slot
