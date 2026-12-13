import FVLT.Prime

/-! Cardinal rank for fixed logarithmic lifts. The only transcendence input
is the finite-tuple property FVLT.LogRank. -/
open Module Set IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Cardinal
noncomputable section
namespace FVLT

/-- A finite tuple attaining maximal transcendence degree is algebraically independent.
Work in the generated algebra so its generators span it as an algebra. -/
theorem independent_of_logRank_fin (H : LogRank) {d : ℕ} (x : Fin d → ℂ)
    (he : ∀ i, Complex.exp (x i) ∈ algebraicClosure ℚ ℂ) (hx : LinearIndependent ℚ x) :
    AlgebraicIndependent ℚ x := by
  let B := Algebra.adjoin ℚ (range x)
  let y : Fin d → B := fun i => ⟨x i, Algebra.subset_adjoin (mem_range_self i)⟩
  have ht : Algebra.adjoin ℚ (range y) = ⊤ := by
    apply top_unique
    intro z _
    have h : (z : ℂ) ∈ (Algebra.adjoin ℚ (range y)).map B.val := by
      rw [← Algebra.adjoin_image, ← Set.range_comp]
      exact z.property
    obtain ⟨w, hw, e⟩ := h
    exact (show w = z from Subtype.ext e) ▸ hw
  have ha : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range y)) B := by
    rw [ht]
    exact ⟨fun z => isAlgebraic_algebraMap (⟨z, trivial⟩ : (⊤ : Subalgebra ℚ B))⟩
  have h := H d x he hx
  rw [← trdeg_add_eq ℚ B, trdeg_eq_zero (R := B), add_zero] at h
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ y
    (by rw [Cardinal.mk_fin, h])
  exact hb.1.map (f := B.val) (fun _ _ _ _ e => Subtype.ext e)

/-- Polynomial relations use only finitely many indices. -/
theorem independent_of_logRank (H : LogRank) {ι : Type} (x : ι → ℂ)
    (he : ∀ i, Complex.exp (x i) ∈ algebraicClosure ℚ ℂ) (hx : LinearIndependent ℚ x) :
    AlgebraicIndependent ℚ x := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let := ht.fintype
  let e := Fintype.equivFin t
  let f : Fin (Fintype.card t) → ι := fun i => (e.symm i).val
  have h := independent_of_logRank_fin H (x ∘ f) (fun i => he (f i))
    (hx.comp f (Subtype.val_injective.comp e.symm.injective))
  simpa [Function.comp_def, f] using h.comp e e.injective

/-- An arbitrary family of finite-support rows. No common finite support is needed. -/
def sparseLifts {ι σ : Type} (a : ι → σ →₀ ℚ) (x : σ → ℂ) : ι → ℂ :=
  (Finsupp.linearCombination ℚ x) ∘ a

theorem cardinal_rank_identity (H : LogRank) {ι σ : Type}
    (a : ι → σ →₀ ℚ) (x : σ → ℂ) (hx : LinearIndependent ℚ x)
    (he : ∀ v : σ →₀ ℚ, Complex.exp (Finsupp.linearCombination ℚ x v) ∈
      algebraicClosure ℚ ℂ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (sparseLifts a x))) =
      Module.rank ℚ (Submodule.span ℚ (range a)) := by
  let S := Submodule.span ℚ (range a)
  let b := Basis.ofVectorSpace ℚ S
  let f := Finsupp.linearCombination ℚ x
  let g := f.comp S.subtype
  have hg : Function.Injective g :=
    (linearIndependent_iff_injective_finsuppLinearCombination.mp hx).comp S.subtype_injective
  have hy := independent_of_logRank H (g ∘ b) (fun i => he (b i))
    (b.linearIndependent.map' g (LinearMap.ker_eq_bot.mpr hg))
  have hs : Submodule.span ℚ (range (sparseLifts a x)) = Submodule.span ℚ (range (g ∘ b)) := by
    change Submodule.span ℚ (range (f ∘ a)) = _
    rw [Set.range_comp, ← Submodule.map_span, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top]
    rw [show g = f.comp S.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  rw [field_of_span hs, trdeg_range _ hy, b.mk_eq_rank'']

end FVLT
#print axioms FVLT.cardinal_rank_identity
