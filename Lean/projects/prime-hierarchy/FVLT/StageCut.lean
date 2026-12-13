import FVLT.HierarchyGrowth

/-! Transfer lemmas. No implementation of L is assumed or supplied. -/
open Set
open scoped Cardinal
namespace FVLT.PrimeBoundary.Hierarchy

variable {ι : Type} [LinearOrder ι] (T : Tower ι) (cut : ι)

theorem at_cut (stable : ∀ i, cut ≤ i → T.level i = T.level cut) :
    T.total = T.level cut := by
  refine Subset.antisymm (iUnion_subset fun i => ?_) (T.into_total cut)
  rcases le_total i cut with h | h
  · exact T.mono h
  · exact (stable i h).subset

theorem growth_below (continuous : T.level cut = ⋃ i < cut, T.level i)
    (early : ∀ i, i < cut → (T.level i).Countable)
    (large : ¬ (T.level cut).Countable) (i : ι) (hi : i < cut) :
    ∃ j, i < j ∧ j < cut ∧ T.level i ⊂ T.level j := by
  by_contra h
  apply large
  apply (early i hi).mono
  rw [continuous]
  refine iUnion_subset fun j => iUnion_subset fun hj => ?_
  rcases le_or_gt j i with hji | hij
  · exact T.mono hji
  · exact of_not_not fun hn => h ⟨j,hij,hj,T.mono hij.le,hn⟩

theorem intermediate_at_cut (stable : ∀ i, cut ≤ i → T.level i = T.level cut)
    (upper : # (T.level cut) ≤ ℵ₁) :
    (ℵ₀ < #T.total ∧ #T.total < 𝔠) ↔
      (¬ (T.level cut).Countable ∧ (ℵ₁ : Cardinal.{0}) < 𝔠) := by
  rw [at_cut T cut stable, ← Cardinal.le_aleph0_iff_set_countable, not_le]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,lt_of_le_of_lt (Cardinal.aleph_one_le_iff.mpr h) k⟩
  · rintro ⟨h,k⟩
    exact ⟨h,lt_of_le_of_lt upper k⟩

end FVLT.PrimeBoundary.Hierarchy
