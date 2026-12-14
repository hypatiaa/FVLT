import FVLT.ProperContinuum
import FVLT.DiagonalAgreement

/-! A single transfinite enumeration yields all sizes inside one proper algebra. -/
open Set MeasureTheory Cardinal
namespace FVLT.PrimeBoundary

def asPoints (B : Set Selection) : Set Cube := {x | {p | x p = true} ∈ B}

theorem full_patterns {B : Set Selection} (h : finiteSelections ⊆ B) :
    patterns (asPoints B) = patterns Set.univ := by
  apply intermediate_agreement _ (subset_univ _)
  rintro _ ⟨n,rfl⟩
  apply h
  rw [← squarefree_supports]
  exact mem_range_self n

/-- The function outside the initial ordinal of the continuum is irrelevant. -/
theorem enumerate_free {E : Selection} (h : E.Infinite) :
    ∃ f : Ordinal.{0} → Selection, InjOn f (Iio (𝔠 : Cardinal.{0}).ord) ∧
      f '' Iio (𝔠 : Cardinal.{0}).ord = 𝒫 E := by
  classical
  let o := (𝔠 : Cardinal.{0}).ord
  obtain ⟨e⟩ : Nonempty (Iio o ≃ ↥(𝒫 E)) := by
    apply Cardinal.lift_mk_eq'.mp
    rw [mk_Iio_ordinal, free_card h]
    simp [o]
  let f : Ordinal.{0} → Selection := fun i => if hi : i < o then (e ⟨i,hi⟩).val else ∅
  have eval (i : Ordinal.{0}) (hi : i ∈ Iio o) : f i = (e ⟨i,hi⟩).val :=
    dite_eq_left hi
  refine ⟨f, ?_, Subset.antisymm ?_ ?_⟩
  · intro i hi j hj eq
    rw [eval i hi, eval j hj] at eq
    exact congrArg Subtype.val (e.injective (Subtype.ext eq))
  · rintro _ ⟨i,hi,rfl⟩
    rw [eval i hi]
    exact (e ⟨i,hi⟩).property
  · intro A hA
    obtain ⟨i,hi⟩ := e.surjective ⟨A,hA⟩
    exact ⟨i.val,i.property,(eval i.val i.property).trans (congrArg Subtype.val hi)⟩

theorem prefix_card {f : Ordinal.{0} → Selection}
    (hf : InjOn f (Iio (𝔠 : Cardinal.{0}).ord)) {κ : Cardinal.{0}} (hk : κ ≤ 𝔠) :
    #(f '' Iio κ.ord) = κ := by
  have hi := hf.mono (Iio_subset_Iio (ord_le_ord.mpr hk))
  have eq := mk_image_eq_of_injOn_lift f _ hi
  rw [mk_Iio_ordinal, card_ord] at eq
  simpa using eq

def levels (f : Ordinal.{0} → Selection) (κ : Cardinal.{0}) : Set Selection :=
  generateSetAlgebra (finiteSelections ∪ f '' Iio κ.ord)

theorem levels_mono (f : Ordinal.{0} → Selection) {κ μ : Cardinal.{0}} (h : κ ≤ μ) :
    levels f κ ⊆ levels f μ :=
  generateSetAlgebra_mono (union_subset_union (Subset.refl _)
    (image_mono (Iio_subset_Iio (ord_le_ord.mpr h))))

theorem nested_spectrum {E : Selection} (he : E.Infinite) (hc : Eᶜ.Infinite) :
    ∃ B : Cardinal.{0} → Set Selection,
      B 𝔠 = traceAlgebra E ∧
      (∀ κ, ℵ₀ ≤ κ → κ ≤ 𝔠 →
        IsSetAlgebra (B κ) ∧ finiteSelections ⊆ B κ ∧ #(B κ) = κ ∧
        B κ ⊆ traceAlgebra E ∧ B κ ≠ Set.univ ∧ patterns (asPoints (B κ)) = patterns Set.univ) ∧
      ∀ κ μ, ℵ₀ ≤ κ → κ < μ → μ ≤ 𝔠 → B κ ⊂ B μ := by
  obtain ⟨f,hf,ht⟩ := enumerate_free he
  have top : levels f 𝔠 = traceAlgebra E := by rw [levels, ht, trace_generated]
  have size (κ : Cardinal.{0}) (lo : ℵ₀ ≤ κ) (hi : κ ≤ 𝔠) : #(levels f κ) = κ := by
    rw [levels, with_finite_card, prefix_card hf hi, max_eq_right lo]
  refine ⟨levels f, top, ?_, ?_⟩
  · intro κ lo hi
    have hs : levels f κ ⊆ traceAlgebra E := (levels_mono f hi).trans top.subset
    have hd : finiteSelections ⊆ levels f κ := subset_union_left.trans self_subset_generateSetAlgebra
    refine ⟨isSetAlgebra_generateSetAlgebra, hd, size κ lo hi, hs, ?_, full_patterns hd⟩
    intro eq
    exact trace_proper hc (eq_univ_of_univ_subset (eq ▸ hs))
  · intro κ μ lo lt hi
    refine ⟨levels_mono f lt.le, fun back => ?_⟩
    have bad := mk_le_mk_of_subset back
    rw [size μ (lo.trans lt.le) hi, size κ lo (lt.le.trans hi)] at bad
    exact lt.not_ge bad

theorem exists_nested_spectrum :
    ∃ B : Cardinal.{0} → Set Selection,
      (∀ κ, ℵ₀ ≤ κ → κ ≤ 𝔠 → IsSetAlgebra (B κ) ∧ finiteSelections ⊆ B κ ∧
        #(B κ) = κ ∧ B κ ≠ Set.univ ∧ patterns (asPoints (B κ)) = patterns Set.univ) ∧
      ∀ κ μ, ℵ₀ ≤ κ → κ < μ → μ ≤ 𝔠 → B κ ⊂ B μ := by
  obtain ⟨E,_,he,hc⟩ := split_infinite infinite_univ
  obtain ⟨B,_,hs,hm⟩ := nested_spectrum he (hc.mono fun _ hx => hx.2)
  refine ⟨B, ?_, hm⟩
  intro κ lo hi
  obtain ⟨ha,hd,hk,_,hp,hf⟩ := hs κ lo hi
  exact ⟨ha,hd,hk,hp,hf⟩

end FVLT.PrimeBoundary
#print axioms FVLT.PrimeBoundary.full_patterns
#print axioms FVLT.PrimeBoundary.enumerate_free
#print axioms FVLT.PrimeBoundary.prefix_card
#print axioms FVLT.PrimeBoundary.levels_mono
#print axioms FVLT.PrimeBoundary.nested_spectrum
#print axioms FVLT.PrimeBoundary.exists_nested_spectrum
