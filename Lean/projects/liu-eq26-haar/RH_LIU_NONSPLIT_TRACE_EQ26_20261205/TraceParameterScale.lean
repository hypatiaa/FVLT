import TraceShellAssembly
import ScalarNormShell
import NonsplitUnitaryHaar

/-! In Liu's coordinates the second hyperbolic entry is t*(τr+κ).
The inverse-pivot and trace moduli cancel. A fixed-field unit changes t and
the orthogonal vector, leaving κ and the solved trace ratio unchanged. -/

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.WeightedHaar

section UnitHaar

variable {L : Type*} [NontriviallyNormedField L] [LocallyCompactSpace L]
  [ProperSpace L] [MeasurableSpace L] [BorelSpace L]

set_option linter.overlappingInstances false in
/-- Norm-one multiplication preserves the original scalar Haar, as seen on the
compact unit ball of positive mass. -/
theorem mulUnit_preserving_haar (μ : Measure L) [μ.IsAddHaarMeasure] [Regular μ]
    (c : Lˣ) (hc : ‖(c : L)‖ = 1) :
    MeasurePreserving (fun x : L => (c : L) * x) μ μ := by
  have hm : Measurable (fun x : L => (c : L) * x) := measurable_id.const_mul _
  have hmap : Measure.map (fun x : L => (c : L) * x) μ = distribHaarChar L c⁻¹ • μ := by
    simpa only [add_zero] using map_affine_haar μ c 0
  refine ⟨hm, ?_⟩
  rw [hmap, Liu.NonsplitUnitary.haarChar_eq_one_of_norm μ c hc, one_smul]

end UnitHaar

section TraceVector

variable {K L J : Type*} [Field K] [Field L] [Algebra K L]

/-- The inverse of the trace chart in the coordinates of Liu's hyperbolic pair
and the orthogonal block. The skew coordinate is an element of the trace kernel. -/
def traceVector (sec : K →+ L) (a : Lˣ → Kˣ) (b : (J → L) → K)
    (s : K) (t : Lˣ) (x : J → L) (κ : L) : L × ((J → L) × L) :=
  ((t : L), x, (t : L) * (sec ((s - b x) / (a t : K)) + κ))

/-- The actual trace chart return under a whole-vector scaling. The fixed-field
scalar multiplies both hyperbolic entries. The ratio and skew coordinate stay fixed. -/
theorem traceVector_scale (sec : K →+ L) (a : Lˣ → Kˣ) (b : (J → L) → K)
    (s β : K) (c : Kˣ) (t : Lˣ) (x : J → L) (κ : L)
    (hβ : (c : K)^2 * s = β)
    (ha : (a (Units.map (algebraMap K L) c * t) : K) = (c : K)^2 * (a t : K))
    (hb : b (fun j => algebraMap K L (c : K) * x j) = (c : K)^2 * b x) :
    traceVector sec a b β (Units.map (algebraMap K L) c * t)
      (fun j => algebraMap K L (c : K) * x j) κ =
    let z := traceVector sec a b s t x κ
    (algebraMap K L (c : K) * z.1, (fun j => algebraMap K L (c : K) * z.2.1 j),
      algebraMap K L (c : K) * z.2.2) := by
  have hratio : (β - b (fun j => algebraMap K L (c : K) * x j)) /
      (a (Units.map (algebraMap K L) c * t) : K) = (s - b x) / (a t : K) := by
    rw [ha, hb, ← hβ, ← mul_sub]
    exact mul_div_mul_left _ _ (pow_ne_zero _ c.ne_zero)
  simp only [traceVector, hratio, Units.val_mul, Units.coe_map, mul_assoc]
  rfl

/-- The two zero-valued hyperbolic coordinates are unaffected by nonzero
whole-vector normalization on the chosen shell. -/
theorem hyperbolic_exception_scale_iff (r : L) (hr : r ≠ 0) (z : L × ((J → L) × L)) :
    r * z.1 = 0 ∨ r * z.2.2 = 0 ↔ z.1 = 0 ∨ z.2.2 = 0 := by
  simp [hr]

end TraceVector

#print axioms mulUnit_preserving_haar
#print axioms traceVector_scale
#print axioms hyperbolic_exception_scale_iff

end Liu.NonsplitTrace

