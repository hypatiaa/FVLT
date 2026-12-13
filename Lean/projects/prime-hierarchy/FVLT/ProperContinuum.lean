import FVLT.BooleanSpectrum

/-! Free choices on E and finite or cofinite trace on the remaining primes. -/
open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary

abbrev Selection := Set Nat.Primes

theorem split_infinite {S : Selection} (h : S.Infinite) :
    ∃ E : Selection, E ⊆ S ∧ E.Infinite ∧ (S \ E).Infinite := by
  let : Infinite S := h.to_subtype
  let f : ℕ → Nat.Primes := fun n => (Infinite.natEmbedding S n).val
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (Infinite.natEmbedding S).injective
  refine ⟨range (fun n : ℕ => f (2*n)), ?_, ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (Infinite.natEmbedding S (2*n)).property
  · exact infinite_range_of_injective fun i j e => by have := hf e; omega
  · have hi : Function.Injective (fun n : ℕ => f (2*n+1)) := by
      intro i j e
      have := hf e
      omega
    apply (infinite_range_of_injective hi).mono
    rintro _ ⟨n,rfl⟩
    refine ⟨(Infinite.natEmbedding S (2*n+1)).property, ?_⟩
    rintro ⟨m,hm⟩
    have := hf hm
    omega

def traceAlgebra (E : Selection) : Set Selection :=
  {A | (A ∩ Eᶜ).Finite ∨ (Aᶜ ∩ Eᶜ).Finite}

theorem trace_algebra (E : Selection) : IsSetAlgebra (traceAlgebra E) where
  empty_mem := Or.inl (finite_empty.subset inter_subset_left)
  compl_mem := by
    rintro A (ha | ha)
    · exact Or.inr (by rwa [compl_compl])
    · exact Or.inl ha
  union_mem := by
    rintro A B (ha | ha) (hb | hb)
    · exact Or.inl (by rw [union_inter_distrib_right]; exact ha.union hb)
    · exact Or.inr (hb.subset (inter_subset_inter (compl_subset_compl.mpr subset_union_right) (Subset.refl _)))
    · exact Or.inr (ha.subset (inter_subset_inter (compl_subset_compl.mpr subset_union_left) (Subset.refl _)))
    · exact Or.inr (ha.subset (inter_subset_inter (compl_subset_compl.mpr subset_union_left) (Subset.refl _)))

theorem trace_finite (E : Selection) : finiteSelections ⊆ traceAlgebra E :=
  fun _ h => Or.inl ((show Set.Finite _ from h).subset inter_subset_left)

theorem trace_free (E : Selection) : 𝒫 E ⊆ traceAlgebra E := by
  intro A h
  refine Or.inl (finite_empty.subset ?_)
  exact fun _ hx => (hx.2 (h hx.1)).elim

theorem trace_generated (E : Selection) :
    generateSetAlgebra (finiteSelections ∪ 𝒫 E) = traceAlgebra E := by
  apply Subset.antisymm
  · exact (trace_algebra E).generateSetAlgebra_subset (union_subset (trace_finite E) (trace_free E))
  have build : ∀ A : Selection, (A ∩ Eᶜ).Finite →
      A ∈ generateSetAlgebra (finiteSelections ∪ 𝒫 E) := by
    intro A h
    have ha : A ∩ E ∈ finiteSelections ∪ 𝒫 E := Or.inr inter_subset_right
    have hb : A ∩ Eᶜ ∈ finiteSelections ∪ 𝒫 E := Or.inl h
    have hu := isSetAlgebra_generateSetAlgebra.union_mem
      (self_subset_generateSetAlgebra ha) (self_subset_generateSetAlgebra hb)
    rwa [← inter_union_distrib_left, union_compl_self, inter_univ] at hu
  rintro A (ha | ha)
  · exact build A ha
  · simpa using isSetAlgebra_generateSetAlgebra.compl_mem (build Aᶜ ha)

theorem trace_proper {E : Selection} (h : Eᶜ.Infinite) : traceAlgebra E ≠ univ := by
  obtain ⟨A,hs,hi,hj⟩ := split_infinite h
  intro he
  have ha : A ∈ traceAlgebra E := he.symm ▸ mem_univ A
  rcases ha with ha | ha
  · exact hi (ha.subset (subset_inter (Subset.refl _) hs))
  · exact hj (ha.subset fun _ hx => ⟨hx.2,hx.1⟩)

theorem free_card {E : Selection} (h : E.Infinite) : #(𝒫 E) = 𝔠 := by
  let : Infinite E := h.to_subtype
  rw [Cardinal.mk_powerset, Cardinal.mk_eq_aleph0 E, Cardinal.two_power_aleph0]

theorem trace_card {E : Selection} (h : E.Infinite) : #(traceAlgebra E) = 𝔠 := by
  rw [← trace_generated, with_finite_card, free_card h,
    max_eq_right Cardinal.aleph0_lt_continuum.le]

theorem proper_continuum :
    ∃ B : Set Selection, IsSetAlgebra B ∧ finiteSelections ⊆ B ∧ B ≠ univ ∧ #B = 𝔠 := by
  obtain ⟨E,_,h,k⟩ := split_infinite infinite_univ
  have kc : Eᶜ.Infinite := k.mono (fun _ hx => hx.2)
  exact ⟨_, trace_algebra E, trace_finite E, trace_proper kc, trace_card h⟩

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.split_infinite
#print axioms FVLT.PrimeBoundary.trace_algebra
#print axioms FVLT.PrimeBoundary.trace_finite
#print axioms FVLT.PrimeBoundary.trace_free
#print axioms FVLT.PrimeBoundary.trace_generated
#print axioms FVLT.PrimeBoundary.trace_proper
#print axioms FVLT.PrimeBoundary.free_card
#print axioms FVLT.PrimeBoundary.trace_card
#print axioms FVLT.PrimeBoundary.proper_continuum
