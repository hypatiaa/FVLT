import FVLT.SelectionHierarchy

open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary.Hierarchy

/-- A countable algebra can gain a selection while keeping its cardinality. -/
theorem extend_countable (B : Family) (hc : #B = ℵ₀) :
    ∃ C : Family, IsSetAlgebra C ∧ B ⊂ C ∧ #C = ℵ₀ := by
  have h : B ≠ univ := by
    intro e
    rw [e, Cardinal.mk_univ, subsets_card] at hc
    exact Cardinal.aleph0_lt_continuum.ne hc.symm
  obtain ⟨A,ha⟩ := not_forall.mp (fun H => h (eq_univ_of_forall H))
  have hcard : #(insert A B : Family) = ℵ₀ := by
    rw [← singleton_union]
    refine le_antisymm ((Cardinal.mk_union_le _ _).trans ?_)
      (hc.ge.trans (Cardinal.mk_le_mk_of_subset subset_union_right))
    exact Cardinal.add_le_of_le le_rfl
      (Cardinal.le_aleph0_iff_set_countable.mpr (countable_singleton A)) hc.le
  refine ⟨generateSetAlgebra (insert A B),isSetAlgebra_generateSetAlgebra, ?_,
    (generated_card _ hcard.ge).trans hcard⟩
  exact ⟨(subset_insert _ _).trans self_subset_generateSetAlgebra,
    fun back => ha (back (self_subset_generateSetAlgebra (mem_insert _ _)))⟩

theorem strict_countable_tower :
    ∃ T : Tower ℕ, StrictMono T.level ∧ (∀ i, #(T.level i) = ℵ₀) ∧
      #T.total = ℵ₀ ∧ ¬ KeepsChainLimits (asPoints T.total) := by
  let State := {B : Family // IsSetAlgebra B ∧ finiteSelections ⊆ B ∧ #B = ℵ₀}
  let start : State := ⟨finiteCofinite,finiteCofinite_algebra,fun _ h => Or.inl h,
    finiteCofinite_card⟩
  have next (B : State) : ∃ C : State, B.val ⊂ C.val := by
    obtain ⟨C,ha,hs,hc⟩ := extend_countable B.val B.property.2.2
    exact ⟨⟨C,ha,B.property.2.1.trans hs.1,hc⟩,hs⟩
  choose step hstep using next
  let u : ℕ → State := Nat.rec start (fun _ B => step B)
  have hs : StrictMono (fun i => (u i).val) := strictMono_nat_of_lt_succ fun i => hstep (u i)
  let T : Tower ℕ := ⟨_,hs.monotone,fun i => (u i).property.1,fun i => (u i).property.2.1⟩
  have hc (i : ℕ) : #(T.level i) = ℵ₀ := (u i).property.2.2
  have c (i : ℕ) := Cardinal.le_aleph0_iff_set_countable.mp (hc i).le
  exact ⟨T,hs,hc,T.countable_total c,T.countable_escape c⟩

/-- Generate an algebra at each level of an increasing family of descriptions. -/
def generated {ι : Type} [Preorder ι] (S : ι → Family) (hs : Monotone S) : Tower ι where
  level i := generateSetAlgebra (finiteSelections ∪ S i)
  mono := fun _ _ h => generateSetAlgebra_mono (union_subset_union (Subset.refl _) (hs h))
  algebra _ := isSetAlgebra_generateSetAlgebra
  base _ := subset_union_left.trans self_subset_generateSetAlgebra

variable {ι : Type} [LinearOrder ι] (S : ι → Family) (hs : Monotone S)

theorem generated_size (i : ι) :
    #((generated S hs).level i) = max ℵ₀ #(S i) := with_finite_card _

theorem generated_union [Nonempty ι] :
    (generated S hs).total = generateSetAlgebra (finiteSelections ∪ ⋃ i, S i) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    exact generateSetAlgebra_mono (union_subset_union (Subset.refl _) (subset_iUnion S i))
  · apply (generated S hs).total_algebra.generateSetAlgebra_subset
    apply union_subset (generated S hs).total_base
    exact iUnion_subset fun i => (subset_union_right.trans self_subset_generateSetAlgebra).trans
      ((generated S hs).into_total i)

theorem no_extra_sets (i : ι) (ha : IsSetAlgebra (S i)) (hd : finiteSelections ⊆ S i) :
    (generated S hs).level i = S i :=
  Subset.antisymm (ha.generateSetAlgebra_subset (union_subset hd (Subset.refl _)))
    (subset_union_right.trans self_subset_generateSetAlgebra)

theorem gap_iff (i j : ι) (hi : IsSetAlgebra (S i)) (hj : IsSetAlgebra (S j))
    (di : finiteSelections ⊆ S i) (dj : finiteSelections ⊆ S j) :
    (generated S hs).level i = (generated S hs).level j ↔ S i = S j := by
  rw [no_extra_sets S hs i hi di,no_extra_sets S hs j hj dj]

theorem first_entry [WellFoundedLT ι] (T : Tower ι) {A : Selection} (h : A ∈ T.total) :
    ∃ i, ∀ j, A ∈ T.level j ↔ i ≤ j := by
  have ne : {j | A ∈ T.level j}.Nonempty := mem_iUnion.mp h
  let i := wellFounded_lt.min _ ne
  have hi : A ∈ T.level i := wellFounded_lt.min_mem _ ne
  exact ⟨i,fun j => ⟨fun hj => le_of_not_gt (wellFounded_lt.not_lt_min {l | A ∈ T.level l} (x := j) hj),
    fun e => T.mono e hi⟩⟩

end FVLT.PrimeBoundary.Hierarchy
