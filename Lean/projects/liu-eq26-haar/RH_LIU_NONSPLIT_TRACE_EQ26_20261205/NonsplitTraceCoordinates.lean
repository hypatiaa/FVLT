import TraceParameterScale
import Mathlib.RingTheory.Norm.Defs

/-! Discharge the coordinate transformations of the nonsplit local chart:
the determinant is the actual quadratic field norm, and the inverse
chart uses Liu's trace-one section and actual skew coordinate. -/

open Function Set Matrix Module MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.FloorHaar

section Norm

variable {K L : Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NontriviallyNormedField L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
  [Algebra K L] [FiniteDimensional K L]

/-- The multiplicative norm on extension-field units. -/
noncomputable def unitFieldNorm : Lˣ →* Kˣ :=
  Units.map (Algebra.norm K : L →* K)

omit [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L] in
/-- Scalar multiplication in a quadratic extension multiplies the field norm
exactly by the square of that scalar. -/
theorem unitFieldNorm_scalar (hdegree : Module.finrank K L = 2) (c : Kˣ) (t : Lˣ) :
    (unitFieldNorm (K := K) (Units.map (algebraMap K L) c * t) : K) =
      (c : K) ^ 2 * (unitFieldNorm (K := K) t : K) := by
  change Algebra.norm K (algebraMap K L (c : K) * (t : L)) = _
  rw [map_mul, Algebra.norm_algebraMap, hdegree]
  rfl

omit [FiniteDimensional K L] in
set_option linter.overlappingInstances false in
/-- In any Haar-compatible K-basis of L, multiplication by t has determinant
the actual field norm, giving Liu's exact local modulus. -/
theorem haarModulus_eq_unitFieldNorm {J : Type*} [Fintype J] [DecidableEq J]
    [MeasurableAdd₂ K] (basis : Basis J K L)
    (μK : Measure K) (μL : Measure L)
    [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    [μL.IsAddHaarMeasure] [Regular μL]
    (e : L ≃ᵐ (J → K)) (he : MeasurePreserving e μL (Measure.pi fun _ : J => μK))
    (he' : ∀ x j, e x j = basis.repr x j) (t : Lˣ)
    (B : Set K) (hpos : μK B ≠ 0) (hfin : μK B ≠ ⊤) :
    distribHaarChar L t = distribHaarChar K (unitFieldNorm (K := K) t) := by
  let f : L →ₗ[K] L := Algebra.lmul K L (↑t⁻¹ : L)
  let M := LinearMap.toMatrix basis basis f
  have hdet : M.det = (↑(unitFieldNorm (K := K) t)⁻¹ : K) := by
    rw [show (↑(unitFieldNorm (K := K) t)⁻¹ : K) = Algebra.norm K (↑t⁻¹ : L) by rfl,
      Algebra.norm_eq_matrix_det basis]
    rfl
  have hmul (y : L) : e ((↑t⁻¹ : L) * y) = M.mulVec (e y) := by
    funext j
    have hy : (e y : J → K) = basis.repr y := funext (he' y)
    rw [he', hy]
    change basis.repr (f y) j = (M.mulVec (basis.repr y)) j
    rw [LinearMap.toMatrix_mulVec_repr]
  simpa only [inv_inv] using haarModulus_eq_det_of_coordinates μK μL e he t M
    (unitFieldNorm (K := K) t)⁻¹ hdet hmul B hpos hfin

end Norm

section Coordinates

variable {K L X : Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K]
  [BorelSpace K] [SecondCountableTopology K]
  [NontriviallyNormedField L] [LocallyCompactSpace L] [MeasurableSpace L]
  [BorelSpace L] [SecondCountableTopology L] [MeasurableSpace X]

variable (tr : L →+ K) (sec : K →+ L) (hsec : ∀ r, tr (sec r) = r)
  [MeasurableSpace tr.ker]
  (t : X → Lˣ) (a : X → Kˣ) (b : X → K)

/-- The actual coordinate equivalence of Liu's live trace chart, after moving
the norm value to the final coordinate. -/
def traceCoordinates
    (ht : Measurable fun x => (t x : L)) (ha : Measurable fun x => (a x : K))
    (hb : Measurable b) (he : Measurable (traceSplit tr sec hsec))
    (hi : Measurable ((traceSplit tr sec hsec).symm)) : X × L ≃ᵐ (X × tr.ker) × K where
  toFun p := ((p.1, (tracePivot tr sec hsec (t p.1) (a p.1) (b p.1) p.2).2),
    (tracePivot tr sec hsec (t p.1) (a p.1) (b p.1) p.2).1)
  invFun p := (p.1.1, (t p.1.1 : L) *
    (traceSplit tr sec hsec).symm ((p.2 - b p.1.1) / (a p.1.1 : K), p.1.2))
  left_inv p := by
    change (p.1, (t p.1 : L) * (traceSplit tr sec hsec).symm
      ((((a p.1 : K) * (traceSplit tr sec hsec ((↑(t p.1)⁻¹ : L) * p.2)).1
        + b p.1) - b p.1) / (a p.1 : K),
        (traceSplit tr sec hsec ((↑(t p.1)⁻¹ : L) * p.2)).2)) = p
    rw [add_sub_cancel_right, mul_comm (a p.1 : K), mul_div_cancel_right₀ _ (a p.1).ne_zero,
      Prod.eta, AddEquiv.symm_apply_apply, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
  right_inv p := by
    let x := p.1.1
    let v := ((p.2 - b x) / (a x : K), p.1.2)
    have hh : traceSplit tr sec hsec ((↑(t x)⁻¹ : L) * ((t x : L) *
        (traceSplit tr sec hsec).symm v)) = v := by
      rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
        AddEquiv.apply_symm_apply]
    have hsolve : (a x : K) * v.1 + b x = p.2 := by
      change (a x : K) * ((p.2 - b x) / (a x : K)) + b x = p.2
      rw [mul_comm (a x : K), div_mul_cancel₀ _ (a x).ne_zero, sub_add_cancel]
    change ((x, (traceSplit tr sec hsec ((↑(t x)⁻¹ : L) * ((t x : L) *
        (traceSplit tr sec hsec).symm v))).2),
      (a x : K) * (traceSplit tr sec hsec ((↑(t x)⁻¹ : L) * ((t x : L) *
        (traceSplit tr sec hsec).symm v))).1 + b x) = p
    rw [hh,hsolve]
  measurable_toFun := by
    have ht' : Measurable fun p : X × L => (↑(t p.1)⁻¹ : L) := by
      convert (ht.comp (measurable_fst : Measurable (Prod.fst : X × L → X))).inv using 1
      funext p
      exact Units.val_inv_eq_inv_val _
    have hpair := he.comp (ht'.mul measurable_snd)
    exact (measurable_fst.prodMk (measurable_snd.comp hpair)).prodMk
      (((ha.comp measurable_fst).mul (measurable_fst.comp hpair)).add (hb.comp measurable_fst))
  measurable_invFun := by
    have hx : Measurable (fun p : (X × tr.ker) × K => p.1.1) :=
      measurable_fst.comp measurable_fst
    have hk : Measurable (fun p : (X × tr.ker) × K => p.1.2) :=
      measurable_snd.comp measurable_fst
    exact hx.prodMk ((ht.comp hx).mul (hi.comp
      (((measurable_snd.sub (hb.comp hx)).div (ha.comp hx)).prodMk hk)))

set_option linter.overlappingInstances false in
/-- The nonsplit trace chart sends the original restricted ambient product Haar
to the product of the pivot/orthogonal/skew parameter measure and norm Haar. -/
theorem traceCoordinates_measurePreserving
    (ht : Measurable fun x => (t x : L)) (ha : Measurable fun x => (a x : K))
    (hb : Measurable b) (he : Measurable (traceSplit tr sec hsec))
    (hi : Measurable ((traceSplit tr sec hsec).symm))
    (μX : Measure X) [SFinite μX]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL] [SigmaFinite μL]
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    (μskew : Measure tr.ker) [SFinite μskew]
    (htrace : MeasurePreserving (traceSplit tr sec hsec) μL (μK.prod μskew))
    (hmod : ∀ x, distribHaarChar L (t x) = distribHaarChar K (a x)) :
    MeasurePreserving (traceCoordinates tr sec hsec t a b ht ha hb he hi)
      (μX.prod μL) ((μX.prod μskew).prod μK) := by
  let piv (x : X) := tracePivot tr sec hsec (t x) (a x) (b x)
  have ht' : Measurable fun p : X × L => (↑(t p.1)⁻¹ : L) := by
    convert (ht.comp (measurable_fst : Measurable (Prod.fst : X × L → X))).inv using 1
    funext p
    exact Units.val_inv_eq_inv_val _
  have hp := he.comp (ht'.mul measurable_snd)
  have hm : Measurable fun p : X × L => (p.1,piv p.1 p.2) :=
    measurable_fst.prodMk
      ((((ha.comp measurable_fst).mul (measurable_fst.comp hp)).add (hb.comp measurable_fst)).prodMk
        (measurable_snd.comp hp))
  have h1 := measurePreserving_pivotProduct μX μL (μK.prod μskew) piv hm
    (fun x => tracePivot_measurePreserving tr sec hsec μL μK μskew htrace (t x) (a x) (b x) (hmod x))
  have hs := (MeasurePreserving.id μX).prod (Measure.measurePreserving_swap (μ := μK) (ν := μskew))
  have h2 := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μX μskew μK)
  exact h2.comp (hs.comp h1)

end Coordinates

#print axioms unitFieldNorm_scalar
#print axioms haarModulus_eq_unitFieldNorm
#print axioms traceCoordinates_measurePreserving

end Liu.NonsplitTrace
