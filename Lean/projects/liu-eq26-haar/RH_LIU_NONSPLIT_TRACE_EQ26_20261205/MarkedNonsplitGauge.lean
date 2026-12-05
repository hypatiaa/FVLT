import NonsplitTraceCoordinates

/-! The marked hyperbolic coordinates and their genuine quadratic norm. -/

open Function Filter Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.FloorHaar

variable {K L J : Type*}
  [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [StarRing L]

/-- Extend the live-pivot unit map arbitrarily at zero. -/
noncomputable def unitOfLive (z : L) : Lˣ := by
  classical
  exact if h : z = 0 then 1 else Units.mk0 z h

omit [StarRing L] in
theorem unitOfLive_val (z : L) (hz : z ≠ 0) : (unitOfLive z : L) = z := by
  simp [unitOfLive, hz]

local notation "V" => L × (J → L)
local notation "A" => V × L

/-- The hyperbolic contribution plus the orthogonal norm. -/
def markedQuadricNorm (tr : L →ₗ[K] K) (b : (J → L) → K) (z : A) : K :=
  tr (star z.1.1 * z.2) + b z.1.2

noncomputable def qPivotUnit (x : V) : Kˣ := unitFieldNorm (unitOfLive x.1)

omit [FiniteDimensional K L] in
theorem markedQuadricNorm_live (tr : L →ₗ[K] K) (b : (J → L) → K)
    (z : A) (hz : z.1.1 ≠ 0)
    (hbar : ∀ w : L, algebraMap K L (Algebra.norm K w) = star w * w) :
    markedQuadricNorm tr b z =
      (qPivotUnit (K := K) z.1 : K) *
        tr (↑(unitOfLive z.1.1)⁻¹ * z.2) + b z.1.2 := by
  have hu := unitOfLive_val z.1.1 hz
  have hu' : (↑(unitOfLive z.1.1)⁻¹ : L) = z.1.1⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hu]
  have hn : (qPivotUnit (K := K) z.1 : K) = Algebra.norm K z.1.1 := by
    change Algebra.norm K (unitOfLive z.1.1 : L) = _
    rw [hu]
  unfold markedQuadricNorm
  rw [hu', hn]
  have hcoef : star z.1.1 * z.2 =
    algebraMap K L (Algebra.norm K z.1.1) * (z.1.1⁻¹ * z.2) := by
    rw [hbar, mul_assoc (star z.1.1), ← mul_assoc z.1.1, mul_inv_cancel₀ hz, one_mul]
  rw [hcoef, ← Algebra.smul_def, map_smul, smul_eq_mul]

section Measure

variable [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L] [ProperSpace L]
  [Fintype J]

set_option linter.overlappingInstances false

omit [FiniteDimensional K L] [StarRing L] in
/-- The fixed-field unit preserves the parameter law of the marked chart. -/
theorem markedParameter_scale_preserving {Z : Type*} [MeasurableSpace Z]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (μskew : Measure Z) [SFinite μskew] (c : Kˣ) (hc : ‖(c : K)‖ = 1) :
    let P := (μL.prod (Measure.pi fun _ : J => μL)).prod μskew
    MeasurePreserving (fun p : V × Z =>
      ((algebraMap K L (c : K) * p.1.1,
        (fun j => algebraMap K L (c : K) * p.1.2 j)), p.2)) P P := by
  let C : Lˣ := Units.map (algebraMap K L) c
  have hC : ‖(C : L)‖ = 1 := by
    change ‖algebraMap K L (c : K)‖ = 1
    rw [norm_algebraMap', hc]
  have h := mulUnit_preserving_haar μL C hC
  exact (h.prod (measurePreserving_pi (fun _ : J => μL) (fun _ : J => μL)
    (fun _ => h))).prod (MeasurePreserving.id μskew)

omit [ProperSpace L] [StarRing L] in
/-- Either hyperbolic coordinate vanishing is a null event for ambient Haar. -/
theorem markedException_ambient_null (μL : Measure L)
    [μL.IsAddHaarMeasure] [SigmaFinite μL] :
    ((μL.prod (Measure.pi fun _ : J => μL)).prod μL)
      {z : A | z.1.1 = 0 ∨ z.2 = 0} = 0 := by
  let D : Set A := ({(0 : L)} ×ˢ (univ : Set (J → L))) ×ˢ (univ : Set L)
  let E : Set A := (univ : Set V) ×ˢ {(0 : L)}
  have hD : ((μL.prod (Measure.pi fun _ : J => μL)).prod μL) D = 0 := by
    dsimp only [D]
    rw [Measure.prod_prod, Measure.prod_prod, measure_singleton, zero_mul, zero_mul]
  have hE : ((μL.prod (Measure.pi fun _ : J => μL)).prod μL) E = 0 := by
    dsimp only [E]
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  apply measure_mono_null _ (measure_union_null hD hE)
  rintro z (hz | hz)
  · exact Or.inl ⟨⟨hz, mem_univ _⟩, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, hz⟩

end Measure

#print axioms markedQuadricNorm_live
#print axioms markedParameter_scale_preserving
#print axioms markedException_ambient_null

end Liu.NonsplitTrace
