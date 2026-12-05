import ActualFixedTrace

/-! Express the normalized basis result in the exact trace-kernel
coordinates consumed by Liu's marked chart. -/

open NumberField Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.FixedCompletion

open Liu.FloorHaar

set_option linter.style.haveILetI false

noncomputable section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "E₀" => maximalRealSubfield E

variable (w : FinitePlace E) (hw : Liu.TopPlaces.conjugatePlace w = w)
  {d q : ℕ} (hd : d % 18480 = 9239) (hq : 0 < q) (hq₀ : 18480 ∣ q)
  {t ζ : E} (ht : t ^ 2 = -(d : E)) (hζ : IsPrimitiveRoot ζ q)

local notation "Kᵥ" => PlaceField (realPlace w)
local notation "L𝓌" => PlaceField w
local notation "O₀" => PlaceIntegers (realPlace w)
local notation "O₁" => PlaceIntegers w
local notation "A" => completionAlgebra (K := E₀) (L := E) (realPlace w) w

include hw hd hq hq₀ ht hζ

set_option linter.overlappingInstances false in
/-- Build the skew measure from the actual real-place Haar. Its integral
skew cell has mass one, and the original trace split preserves measure. -/
theorem liu_actualFixed_skewTraceHaar
    [MeasurableSpace Kᵥ] [BorelSpace Kᵥ] [MeasurableSpace L𝓌] [BorelSpace L𝓌]
    (μ₀ : Measure Kᵥ) [μ₀.IsAddHaarMeasure] [SigmaFinite μ₀]
    (μ₁ : Measure L𝓌) [μ₁.IsAddHaarMeasure]
    (hm₀ : μ₀ (O₀ : Set Kᵥ) = 1) (hm₁ : μ₁ (O₁ : Set L𝓌) = 1) :
    letI := A
    let tr := Algebra.trace Kᵥ L𝓌
    ∃ (τ : L𝓌) (hτ : tr τ = 1) (μβ : Measure tr.toAddMonoidHom.ker),
      SFinite μβ ∧ τ ∈ O₁ ∧ μβ {z | (z : L𝓌) ∈ O₁} = 1 ∧
      MeasurePreserving (traceSplit tr.toAddMonoidHom (scalarTraceSection τ)
        (scalarTraceSection_rightInverse tr τ hτ)) μ₁ (μ₀.prod μβ) := by
  letI := A
  letI := secondCountable_placeField (realPlace w)
  letI := secondCountable_placeField w
  let tr := Algebra.trace Kᵥ L𝓌
  obtain ⟨b, htr, hint, hb, hbi, hbp⟩ := liu_actualFixed_traceHaar w hw hd hq hq₀ ht hζ μ₀ μ₁ hm₀ hm₁
  let τ := b (1, 0)
  have hτ : tr τ = 1 := htr _
  have hτi : τ ∈ O₁ := (hint _).mpr ⟨(O₀).one_mem, (O₀).zero_mem⟩
  let F (x : Kᵥ) : tr.toAddMonoidHom.ker := ⟨b (0, x), htr (0, x)⟩
  have hF : Measurable F :=
    (hb.measurable.comp (measurable_const.prodMk measurable_id)).subtype_mk
  let μβ := Measure.map F μ₀
  have hnorm : μβ {z | (z : L𝓌) ∈ O₁} = 1 := by
    rw [Measure.map_apply hF]
    · have hcell : F ⁻¹' {z | (z : L𝓌) ∈ O₁} = (O₀ : Set Kᵥ) := by
        ext x
        change b (0, x) ∈ O₁ ↔ x ∈ O₀
        exact (hint (0, x)).trans (and_iff_right (O₀).zero_mem)
      rw [hcell, hm₀]
    · exact measurable_subtype_coe (isCompact_placeIntegers w).isClosed.measurableSet
  let sect := scalarTraceSection (K := Kᵥ) τ
  let S := traceSplit tr.toAddMonoidHom sect (scalarTraceSection_rightInverse tr τ hτ)
  have hsect (x : Kᵥ) : sect x = b (x, 0) := by
    change algebraMap Kᵥ L𝓌 x * b (1, 0) = b (x, 0)
    rw [← Algebra.smul_def, ← map_smul]
    simp
  have hS (p : Kᵥ × Kᵥ) : S (b p) = (p.1, F p.2) := by
    refine Prod.ext (htr p) (Subtype.ext ?_)
    change b p - sect (tr (b p)) = b (0, p.2)
    rw [htr, hsect, ← map_sub]
    exact congrArg b (Prod.ext (sub_self _) (sub_zero _))
  let m : (Kᵥ × Kᵥ) ≃ᵐ L𝓌 := ⟨b.toEquiv, hb.measurable, hbi.measurable⟩
  have hm : MeasurePreserving m (μ₀.prod μ₀) μ₁ := hbp
  have hP : MeasurePreserving (fun p : Kᵥ × Kᵥ => (p.1, F p.2))
      (μ₀.prod μ₀) (μ₀.prod μβ) :=
    (MeasurePreserving.id μ₀).prod (show MeasurePreserving F μ₀ μβ from ⟨hF, rfl⟩)
  have hcomp : (fun p : Kᵥ × Kᵥ => (p.1, F p.2)) ∘ m.symm = S := by
    funext x
    exact (hS (b.symm x)).symm.trans (congrArg S (b.apply_symm_apply x))
  have hμ : SFinite μβ := by
    change SFinite (Measure.map F μ₀)
    infer_instance
  exact ⟨τ, hτ, μβ, hμ, hτi, hnorm, hcomp ▸ hP.comp hm.symm⟩

#print axioms liu_actualFixed_skewTraceHaar

end

end Liu.FixedCompletion
