import FVLT.BooleanGeneration
import FVLT.PrimeBoundary

/-! Finite and countable generation on the prime set, starting with squarefree supports. -/
open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary

def finiteSelections : Set (Set Nat.Primes) := {s | s.Finite}

def finiteCofinite : Set (Set Nat.Primes) := {s | s.Finite ∨ sᶜ.Finite}

/-- The generating family consists exactly of the supports of the squarefree bits. -/
theorem squarefree_supports :
    range (fun n : Sq => {p | bits n p = true}) = finiteSelections := by
  classical
  ext s
  constructor
  · rintro ⟨n,rfl⟩
    have h : bits n ∈ range bits := mem_range_self n
    rw [bits_range] at h
    exact h
  · intro h
    change s.Finite at h
    refine ⟨encode h.toFinset, ?_⟩
    ext p
    simp [bits_encode]

theorem finiteSelections_card : #finiteSelections = ℵ₀ := by
  have e : finiteSelections = finiteParts (univ : Set Nat.Primes) := by
    ext s
    simp [finiteSelections, finiteParts]
  have h : #(univ : Set Nat.Primes) = ℵ₀ := by
    rw [Cardinal.mk_univ, Cardinal.mk_eq_aleph0]
  rw [e, finiteParts_card _ h.ge, h]

theorem finiteCofinite_algebra : IsSetAlgebra finiteCofinite where
  empty_mem := Or.inl finite_empty
  compl_mem := by
    rintro s (hs | hs)
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl hs
  union_mem := by
    rintro s t (hs | hs) (ht | ht)
    · exact Or.inl (hs.union ht)
    · exact Or.inr (ht.subset (compl_subset_compl.mpr subset_union_right))
    · exact Or.inr (hs.subset (compl_subset_compl.mpr subset_union_left))
    · exact Or.inr (hs.subset (compl_subset_compl.mpr subset_union_left))

theorem finite_boolean_closure : generateSetAlgebra finiteSelections = finiteCofinite := by
  apply Set.Subset.antisymm
  · exact finiteCofinite_algebra.generateSetAlgebra_subset (fun _ h => Or.inl h)
  · rintro s (hs | hs)
    · exact self_subset_generateSetAlgebra hs
    · have h : sᶜ ∈ generateSetAlgebra finiteSelections := self_subset_generateSetAlgebra hs
      simpa using isSetAlgebra_generateSetAlgebra.compl_mem h

theorem finite_boolean_card : #(generateSetAlgebra finiteSelections) = ℵ₀ :=
  (generated_card finiteSelections finiteSelections_card.ge).trans finiteSelections_card

theorem finiteCofinite_card : #finiteCofinite = ℵ₀ :=
  finite_boolean_closure ▸ finite_boolean_card

/-- On the countable prime set every subset is a countable union of singletons. -/
theorem sigma_full : MeasurableSpace.generateFrom finiteSelections = ⊤ := by
  let : MeasurableSpace Nat.Primes := MeasurableSpace.generateFrom finiteSelections
  have : MeasurableSingletonClass Nat.Primes :=
    ⟨fun p => MeasurableSpace.measurableSet_generateFrom (show {p} ∈ finiteSelections from
      finite_singleton p)⟩
  apply top_unique
  intro s _
  exact (Set.to_countable s).measurableSet

def sigmaSelections : Set (Set Nat.Primes) :=
  {s | @MeasurableSet Nat.Primes (MeasurableSpace.generateFrom finiteSelections) s}

theorem sigma_selections_full : sigmaSelections = univ := by
  unfold sigmaSelections
  rw [sigma_full]
  exact eq_univ_of_forall fun _ => trivial

theorem sigma_card : #sigmaSelections = 𝔠 := by
  rw [sigma_selections_full, Cardinal.mk_univ, subsets_card]

theorem boolean_sigma_gap : #(generateSetAlgebra finiteSelections) < #sigmaSelections := by
  rw [finite_boolean_card, sigma_card]
  exact Cardinal.aleph0_lt_continuum

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.squarefree_supports
#print axioms FVLT.PrimeBoundary.finite_boolean_closure
#print axioms FVLT.PrimeBoundary.finite_boolean_card
#print axioms FVLT.PrimeBoundary.sigma_full
#print axioms FVLT.PrimeBoundary.sigma_card
#print axioms FVLT.PrimeBoundary.boolean_sigma_gap
