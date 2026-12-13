import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.AlgebraicClosure

open IntermediateField Module Set
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
namespace FVLT

theorem trdeg_range {ι : Type} (x : ι → ℂ) (h : AlgebraicIndependent ℚ x) :
    Algebra.trdeg ℚ (adjoin ℚ (range x)) = Cardinal.mk ι := by
  rw [← trdeg_add_eq ℚ (Algebra.adjoin ℚ (range x)), trdeg_eq_zero
    (R := Algebra.adjoin ℚ (range x)), add_zero,
    ← h.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]

theorem field_of_span {s t : Set ℂ} (h : Submodule.span ℚ s = Submodule.span ℚ t) :
    adjoin ℚ s = adjoin ℚ t := by
  have step : ∀ u v : Set ℂ, Submodule.span ℚ u = Submodule.span ℚ v →
      adjoin ℚ u ≤ adjoin ℚ v := by
    intro u v e
    apply adjoin_le_iff.mpr
    have hv : Submodule.span ℚ v ≤ (adjoin ℚ v).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin ℚ v)
    rw [← e] at hv
    exact fun _ hx => hv (Submodule.subset_span hx)
  exact le_antisymm (step s t h) (step t s h.symm)

def LogIndependence : Prop :=
  ∀ (ι : Type) (x : ι → ℂ), (∀ i, Complex.exp (x i) ∈ algebraicClosure ℚ ℂ) →
    LinearIndependent ℚ x → AlgebraicIndependent (algebraicClosure ℚ ℂ) x

/-- Exact type of the full complex Schanuel bound at the pinned OpenAI commit. -/
def SchanuelBound : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℂ), LinearIndependent ℚ x →
    (d : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (range x ∪ range (Complex.exp ∘ x)))

def LogRank : Prop :=
  ∀ (d : ℕ) (x : Fin d → ℂ), (∀ i, Complex.exp (x i) ∈ algebraicClosure ℚ ℂ) →
    LinearIndependent ℚ x → Algebra.trdeg ℚ (adjoin ℚ (range x)) = (d : Cardinal)

theorem of_log_independence (H : LogIndependence) : LogRank := by
  intro d x he hx
  rw [trdeg_range x ((H _ _ he hx).restrictScalars (algebraMap ℚ _).injective),
    Cardinal.mk_fin]

theorem of_schanuel (H : SchanuelBound) : LogRank := by
  intro d x he hx
  let K := adjoin ℚ (range x)
  let E := algebraicClosure K ℂ
  have hsub : adjoin ℚ (range x ∪ range (Complex.exp ∘ x)) ≤ E.restrictScalars ℚ := by
    apply adjoin_le_iff.mpr
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact E.algebraMap_mem (⟨x i, subset_adjoin ℚ _ (mem_range_self i)⟩ : K)
    · exact mem_algebraicClosure_iff.mpr ((mem_algebraicClosure_iff.mp (he i)).tower_top K)
  apply le_antisymm
  · rw [← trdeg_add_eq ℚ (Algebra.adjoin ℚ (range x)), trdeg_eq_zero
      (R := Algebra.adjoin ℚ (range x)), add_zero, Algebra.adjoin_range_eq_range_aeval]
    let f := MvPolynomial.aeval (R := ℚ) x
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin] using
      trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  · have h := (H d x hx).trans (trdeg_le_of_injective (inclusion hsub)
      (IntermediateField.inclusion_injective hsub))
    change (d : Cardinal) ≤ Algebra.trdeg ℚ E at h
    rw [← trdeg_add_eq ℚ K, trdeg_eq_zero (R := K), add_zero] at h
    exact h

variable {m n : Type} [Finite m] [Fintype n]

def lifts (A : Matrix m n ℚ) (x : n → ℂ) : m → ℂ :=
  (Fintype.linearCombination ℚ x) ∘ A.row

theorem rank_identity (H : LogRank) (A : Matrix m n ℚ) (x : n → ℂ)
    (hx : LinearIndependent ℚ x)
    (he : ∀ v : n → ℚ, Complex.exp (Fintype.linearCombination ℚ x v) ∈
      algebraicClosure ℚ ℂ) :
    Algebra.trdeg ℚ (adjoin ℚ (range (lifts A x))) = (A.rank : Cardinal) := by
  let S := Submodule.span ℚ (range A.row)
  let b := Module.finBasis ℚ S
  let f := Fintype.linearCombination ℚ x
  let g := f.comp S.subtype
  have hg : Function.Injective g :=
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hx).comp S.subtype_injective
  have hy := H _ (g ∘ b) (fun i => he (b i)) (b.linearIndependent.map' g
    (LinearMap.ker_eq_bot.mpr hg))
  have hs : Submodule.span ℚ (range (lifts A x)) = Submodule.span ℚ (range (g ∘ b)) := by
    change Submodule.span ℚ (range (f ∘ A.row)) = _
    rw [Set.range_comp, ← Submodule.map_span, Set.range_comp, ← Submodule.map_span,
      b.span_eq, Submodule.map_top]
    rw [show g = f.comp S.subtype from rfl, LinearMap.range_comp, Submodule.range_subtype]
  rw [field_of_span hs, hy, Matrix.rank_eq_finrank_span_row]

end FVLT
#print axioms FVLT.rank_identity
#print axioms FVLT.of_schanuel
#print axioms FVLT.of_log_independence
