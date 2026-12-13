import FVLT.StageSemantics

namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open FVLT.PrimeBoundary.Hierarchy.Arith SetFormula

/-- Reading a raw HF predicate at ordinal codes pulls its index set back along the code. -/
theorem section_as_preimages :
    realSection = (fun B : Set ℕ => ordinalCode ⁻¹' B) '' definableSets := by
  ext A
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨{x | sat (fun _ => x) φ}, ⟨φ, fun _ => Iff.rfl⟩, ?_⟩
    exact Set.ext fun n => (hφ n).symm
  · rintro ⟨B, ⟨φ, hφ⟩, rfl⟩
    exact ⟨φ, fun n => hφ (ordinalCode n)⟩

/-- A fixed translation eliminates HF constants on the ordinal-input diagonal. -/
noncomputable def onOrdinals (φ : SetFormula) : SetFormula :=
  transArith (codeInput (transSet φ))

theorem onOrdinals_spec (φ : SetFormula) :
    pureHF (onOrdinals φ) = true ∧
    ∀ n, sat (fun _ => ordinalCode n) (onOrdinals φ) ↔
      sat (fun _ => ordinalCode n) φ := by
  refine ⟨transArith_pure _, fun n => ?_⟩
  exact (holds_transArith (codeInput (transSet φ)) (fun _ => n)).symm.trans
    ((holds_codeInput (transSet φ) (fun _ => n)).trans
      (holds_transSet φ (fun _ => ordinalCode n)))

theorem pureSection_eq_H :
    {A : Set ℕ | ∃ φ : SetFormula, pureHF φ = true ∧
      ∀ n, n ∈ A ↔ sat (fun _ => ordinalCode n) φ} = H := by
  rw [← Sω1_eq_H]
  ext A
  constructor
  · rintro ⟨φ, _, hφ⟩
    exact ⟨φ, hφ⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨onOrdinals φ, (onOrdinals_spec φ).1,
      fun n => (hφ n).trans ((onOrdinals_spec φ).2 n).symm⟩

#print axioms Sω1_eq_H
#print axioms section_as_preimages
#print axioms onOrdinals_spec
#print axioms pureSection_eq_H
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
