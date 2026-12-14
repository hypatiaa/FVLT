import FVLT.NestedSpectrum
import FVLT.ObservationLimits

/-! Increasing algebras of prime selections. No assumptions about definability. -/
open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary.Hierarchy

abbrev Family := Set Selection

structure Tower (ι : Type) [Preorder ι] where
  level : ι → Family
  mono : Monotone level
  algebra : ∀ i, IsSetAlgebra (level i)
  base : ∀ i, finiteSelections ⊆ level i

namespace Tower
variable {ι : Type} [LinearOrder ι] (T : Tower ι)
def total : Family := ⋃ i, T.level i

theorem into_total (i : ι) : T.level i ⊆ T.total := subset_iUnion _ i

theorem invariant (i j : ι) :
    patterns (asPoints (T.level i)) = patterns (asPoints (T.level j)) :=
  (full_patterns (T.base i)).trans (full_patterns (T.base j)).symm

theorem total_algebra [Nonempty ι] : IsSetAlgebra T.total where
  empty_mem := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact T.into_total i (T.algebra i).empty_mem
  compl_mem := by
    intro A h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact T.into_total i ((T.algebra i).compl_mem hi)
  union_mem := by
    intro A B h k
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp k
    exact T.into_total (max i j) ((T.algebra _).union_mem
      (T.mono (le_max_left _ _) hi) (T.mono (le_max_right _ _) hj))

theorem total_base [Nonempty ι] : finiteSelections ⊆ T.total := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (T.base i).trans (T.into_total i)

theorem total_patterns [Nonempty ι] :
    patterns (asPoints T.total) = patterns univ := full_patterns T.total_base

theorem exhaustion [Nonempty ι] :
    KeepsChainLimits (asPoints T.total) ↔ T.total = univ := by
  have h : range bits ⊆ asPoints T.total := by
    rintro _ ⟨n,rfl⟩
    apply T.total_base
    rw [← squarefree_supports]
    exact mem_range_self n
  rw [chain_limits_iff_full h]
  constructor
  · intro he
    classical
    apply eq_univ_of_forall
    intro A
    have hx : (fun p => decide (p ∈ A)) ∈ asPoints T.total := he.symm ▸ mem_univ _
    change {p | decide (p ∈ A) = true} ∈ T.total at hx
    simpa using hx
  · intro he
    rw [he]
    exact eq_univ_of_forall fun _ => trivial

theorem bounds [Nonempty ι] :
    (⨆ i, #(T.level i)) ≤ #T.total ∧
    #T.total ≤ max (#ι) (⨆ i, #(T.level i)) := by
  refine ⟨Cardinal.iSup_mk_le_mk_iUnion, (Cardinal.mk_iUnion_le T.level).trans ?_⟩
  have h : ℵ₀ ≤ #T.total := finiteSelections_card.ge.trans
    (Cardinal.mk_le_mk_of_subset T.total_base)
  exact (Cardinal.mul_eq_max' (h.trans (Cardinal.mk_iUnion_le T.level))).le

theorem strict_size [Nonempty ι] [SuccOrder ι] (hs : StrictMono T.level) :
    #T.total = max (#ι) (⨆ i, #(T.level i)) := by
  classical
  apply le_antisymm T.bounds.2
  refine max_le ?_ T.bounds.1
  have step (i : ι) : ∃ A ∈ T.total,
      (IsMax i → A = ∅) ∧ (¬ IsMax i → A ∈ T.level (Order.succ i) ∧ A ∉ T.level i) := by
    by_cases h : IsMax i
    · exact ⟨∅, T.total_algebra.empty_mem,fun _ => rfl,fun hn => (hn h).elim⟩
    obtain ⟨A,hA,hB⟩ := exists_of_ssubset (hs (Order.lt_succ_of_not_isMax h))
    exact ⟨A,T.into_total _ hA,fun hm => (h hm).elim,fun _ => ⟨hA,hB⟩⟩
  choose A hm hA using step
  have sep {i j : ι} (lt : i < j) : A i ≠ A j := by
    have hi := (hA i).2 (not_isMax_of_lt lt)
    intro eq
    by_cases h : IsMax j
    · exact hi.2 ((eq.trans ((hA j).1 h)).symm ▸ (T.algebra i).empty_mem)
    · exact ((hA j).2 h).2 (eq ▸ T.mono (Order.succ_le_of_lt lt) hi.1)
  apply Cardinal.mk_le_of_injective (f := fun i => (⟨A i,hm i⟩ : T.total))
  intro i j e
  have eq : A i = A j := congrArg Subtype.val e
  exact le_antisymm (le_of_not_gt fun h => sep h eq.symm) (le_of_not_gt fun h => sep h eq)

theorem ordinal_size (o : Ordinal.{0}) [Nonempty o.ToType] (U : Tower o.ToType)
    (hs : StrictMono U.level) :
    #U.total = max o.card (⨆ i, #(U.level i)) := by
  rw [U.strict_size hs, Cardinal.mk_toType]

theorem countable_total [Nonempty ι] [Countable ι] (h : ∀ i, (T.level i).Countable) :
    #T.total = ℵ₀ :=
  le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr (countable_iUnion h))
    (finiteSelections_card.ge.trans (Cardinal.mk_le_mk_of_subset T.total_base))

theorem countable_escape [Nonempty ι] [Countable ι] (h : ∀ i, (T.level i).Countable) :
    ¬ KeepsChainLimits (asPoints T.total) := by
  rw [T.exhaustion]
  intro e
  have hc := T.countable_total h
  rw [e, Cardinal.mk_univ, subsets_card] at hc
  exact Cardinal.aleph0_lt_continuum.ne hc.symm

end Tower
end FVLT.PrimeBoundary.Hierarchy
