import FVLT.BooleanPrime

/-! The exact cardinal spectrum of prime set algebras containing all finite selections. -/
open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary

/-- This includes empty and finite families of additional generators. -/
theorem with_finite_card (G : Set (Set Nat.Primes)) :
    #(generateSetAlgebra (finiteSelections ∪ G)) = max ℵ₀ #G := by
  have h : #(finiteSelections ∪ G : Set (Set Nat.Primes)) = max ℵ₀ #G := by
    refine le_antisymm ((Cardinal.mk_union_le _ _).trans ?_) (max_le ?_ ?_)
    · rw [finiteSelections_card]
      exact Cardinal.add_le_of_le (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
    · exact finiteSelections_card.ge.trans (Cardinal.mk_le_mk_of_subset subset_union_left)
    · exact Cardinal.mk_le_mk_of_subset subset_union_right
  exact (generated_card _ ((le_max_left _ _).trans h.ge)).trans h

/-- Every cardinal already between aleph zero and the continuum is attained. -/
theorem boolean_spectrum (κ : Cardinal.{0}) :
    (∃ B : Set (Set Nat.Primes), IsSetAlgebra B ∧ finiteSelections ⊆ B ∧ #B = κ) ↔
      ℵ₀ ≤ κ ∧ κ ≤ 𝔠 := by
  constructor
  · rintro ⟨B,_,h,rfl⟩
    exact ⟨finiteSelections_card.ge.trans (Cardinal.mk_le_mk_of_subset h),
      (Cardinal.mk_set_le B).trans_eq subsets_card⟩
  · rintro ⟨hlo,hhi⟩
    have h : κ ≤ #(univ : Set (Set Nat.Primes)) := by
      rw [Cardinal.mk_univ, subsets_card]
      exact hhi
    obtain ⟨G,_,hg⟩ := Cardinal.le_mk_iff_exists_subset.mp h
    refine ⟨generateSetAlgebra (finiteSelections ∪ G), isSetAlgebra_generateSetAlgebra,
      subset_union_left.trans self_subset_generateSetAlgebra, ?_⟩
    rw [with_finite_card, hg, max_eq_right hlo]

/-- A reformulation of CH, with no assertion of either side. -/
theorem ch_iff_no_intermediate_algebra :
    (𝔠 : Cardinal.{0}) = ℵ₁ ↔
      ¬ ∃ B : Set (Set Nat.Primes), IsSetAlgebra B ∧ finiteSelections ⊆ B ∧
        ℵ₀ < #B ∧ #B < 𝔠 := by
  constructor
  · rintro h ⟨B,_,_,lo,hi⟩
    exact (not_lt_of_ge (Cardinal.aleph_one_le_iff.mpr lo)) (hi.trans_eq h)
  · intro hn
    refine le_antisymm (le_of_not_gt ?_) Cardinal.aleph_one_le_continuum
    intro h
    obtain ⟨B,hb,hd,he⟩ := (boolean_spectrum ℵ₁).mpr
      ⟨Cardinal.aleph0_lt_aleph_one.le, h.le⟩
    exact hn ⟨B,hb,hd,Cardinal.aleph0_lt_aleph_one.trans_eq he.symm, he.trans_lt h⟩

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.with_finite_card
#print axioms FVLT.PrimeBoundary.boolean_spectrum
#print axioms FVLT.PrimeBoundary.ch_iff_no_intermediate_algebra
