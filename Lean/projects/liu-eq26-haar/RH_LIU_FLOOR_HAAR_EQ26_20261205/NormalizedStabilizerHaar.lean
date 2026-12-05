import OrbitFloorHaar

/-! Normalize the stabilizer's right Haar by its compact integral subgroup. -/

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Pointwise

namespace Liu.FloorHaar

section Stabilizer

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Invert Mathlib's compact-normalized left Haar to obtain right Haar. -/
noncomputable def normalizedStabilizerRight (A : PositiveCompacts H) : Measure H :=
  (haarMeasure A).inv

/-- The same compact subgroup has mass one after inversion. -/
theorem normalizedStabilizerRight_self [MeasurableInv H] (A : PositiveCompacts H)
    (hA : (A : Set H)⁻¹ = (A : Set H)) : normalizedStabilizerRight A A = 1 := by
  rw [normalizedStabilizerRight, Measure.inv_apply, hA, haarMeasure_self]

instance normalizedStabilizerRight_invariant [MeasurableMul H] [MeasurableInv H]
    (A : PositiveCompacts H) : (normalizedStabilizerRight A).IsMulRightInvariant := by
  unfold normalizedStabilizerRight
  infer_instance

end Stabilizer

section Floor

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace Y] {H : Subgroup G}
  [TopologicalSpace H] [IsTopologicalGroup H] [BorelSpace H] [MeasurableInv H]

/-- Recover the original norm-orbit measure using compact-normalized stabilizer Haar.
The stabilizer mass calibration is supplied by the construction of the Haar measure. -/
theorem floor_quotient_recovery_normed (O : OrbitSection H Y) (ν : Measure Y) [SFinite ν]
    (A : PositiveCompacts H) (hA : (A : Set H)⁻¹ = (A : Set H)) :
    Measure.map O.orbit ((floorMeasure O (normalizedStabilizerRight A) ν).restrict
      ((orbitCoordinates O) '' ((A : Set H) ×ˢ (Set.univ : Set Y)))) = ν :=
  floor_quotient_recovery O (normalizedStabilizerRight A) ν A (normalizedStabilizerRight_self A hA)

end Floor

#print axioms normalizedStabilizerRight_self
#print axioms floor_quotient_recovery_normed

end Liu.FloorHaar
