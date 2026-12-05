import TraceSplitHaar
import LocalMatrixHaar

/-! Liu §10.2 at an unramified nonsplit factor. The exact local Haar
calculation separates the norm coordinate and the trace-zero coordinate. -/

open Function Matrix MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.NonsplitTrace

open Liu.FloorHaar Liu.WeightedHaar

section Pivot

variable {K L : Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K]
  [BorelSpace K]
  [NontriviallyNormedField L] [LocallyCompactSpace L] [MeasurableSpace L]
  [BorelSpace L]

/-- Send the second hyperbolic coordinate to the norm and skew coordinates.
The first hyperbolic coordinate is kept fixed and nonzero. -/
def tracePivot (tr : L →+ K) (sec : K →+ L) (hsec : ∀ r, tr (sec r) = r)
    (t : Lˣ) (a : Kˣ) (b : K) (y : L) : K × tr.ker :=
  let p := traceSplit tr sec hsec ((↑t⁻¹ : L) * y)
  ((a : K) * p.1 + b, p.2)

set_option linter.overlappingInstances false in
/-- The Jacobians of division by the nonzero pivot and of taking the affine
norm value cancel when the extension modulus equals the norm modulus. -/
theorem tracePivot_measurePreserving (tr : L →+ K) (sec : K →+ L)
    (hsec : ∀ r, tr (sec r) = r)
    [MeasurableSpace tr.ker]
    (μL : Measure L) [μL.IsAddHaarMeasure] [Regular μL]
    (μK : Measure K) [μK.IsAddHaarMeasure] [Regular μK]
    (μskew : Measure tr.ker) [SFinite μskew]
    (htrace : MeasurePreserving (traceSplit tr sec hsec) μL (μK.prod μskew))
    (t : Lˣ) (a : Kˣ) (b : K)
    (hmod : distribHaarChar L t = distribHaarChar K a) :
    MeasurePreserving (tracePivot tr sec hsec t a b) μL (μK.prod μskew) := by
  let f (y : L) := (↑t⁻¹ : L) * y
  let e := traceSplit tr sec hsec
  let g (v : K) := (a : K) * v + b
  let G : K × tr.ker → K × tr.ker := Prod.map g id
  have hf : Measurable f := measurable_id.const_mul _
  have hg : Measurable g := (measurable_id.const_mul _).add_const _
  have hG : Measurable G := hg.prodMap measurable_id
  have hmapf : Measure.map f μL = (distribHaarChar L t : ℝ≥0∞) • μL := by
    change Measure.map f μL = distribHaarChar L t • μL
    simpa only [f, add_zero, inv_inv] using map_affine_haar μL t⁻¹ 0
  have hmapG : Measure.map G (μK.prod μskew) =
      (distribHaarChar K a⁻¹ : ℝ≥0∞) • (μK.prod μskew) := by
    rw [show G = Prod.map g id from rfl, ← Measure.map_prod_map μK μskew hg measurable_id,
      Measure.map_id, show Measure.map g μK = distribHaarChar K a⁻¹ • μK from
        map_affine_haar μK a b, Measure.prod_smul_left]
    rfl
  have hcancel : (distribHaarChar L t : ℝ≥0∞) *
        (distribHaarChar K a⁻¹ : ℝ≥0∞) = 1 := by
    rw [hmod, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel, map_one, ENNReal.coe_one]
  change MeasurePreserving (G ∘ (e ∘ f)) μL (μK.prod μskew)
  refine ⟨hG.comp (htrace.measurable.comp hf), ?_⟩
  rw [← Measure.map_map hG (htrace.measurable.comp hf), ← Measure.map_map htrace.measurable hf,
    hmapf, Measure.map_smul _ htrace.measurable.aemeasurable, htrace.map_eq,
    Measure.map_smul _ hG.aemeasurable, hmapG, smul_smul, hcancel, one_smul]

end Pivot

section Product

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Carry out the actual fibrewise change of coordinates in one product
integral, without choosing a different measure for each pivot. -/
theorem measurePreserving_pivotProduct (μX : Measure X) (μY : Measure Y) (μZ : Measure Z)
    [SFinite μY] [SFinite μZ] (piv : X → Y → Z)
    (hm : Measurable (fun p : X × Y => (p.1, piv p.1 p.2)))
    (hp : ∀ x, MeasurePreserving (piv x) μY μZ) :
    MeasurePreserving (fun p : X × Y => (p.1, piv p.1 p.2)) (μX.prod μY) (μX.prod μZ) := by
  refine ⟨hm, (Measure.ext_iff_lintegral _).2 ?_⟩
  intro F hF
  rw [lintegral_map hF hm]
  have hFc : Measurable (fun p : X × Y => F (p.1, piv p.1 p.2)) := hF.comp hm
  rw [lintegral_prod _ hFc.aemeasurable, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro x
  exact (hp x).lintegral_comp (hF.comp (measurable_const.prodMk measurable_id))

end Product

section Modulus

variable {K L J : Type*}
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NontriviallyNormedField L] [LocallyCompactSpace L] [MeasurableSpace L] [BorelSpace L]
  [Fintype J] [DecidableEq J] [MeasurableAdd₂ K]

set_option linter.overlappingInstances false in
/-- A matrix of multiplication in any additive Haar basis identifies the extension
modulus with the modulus of its determinant. The application uses multiplication
in an integral basis of the unramified quadratic ring. -/
theorem haarModulus_eq_det_of_coordinates (μK : Measure K) (μL : Measure L)
    [μK.IsAddHaarMeasure] [Regular μK] [SigmaFinite μK]
    [μL.IsAddHaarMeasure] [Regular μL]
    (e : L ≃ᵐ (J → K)) (he : MeasurePreserving e μL (Measure.pi fun _ : J => μK))
    (t : Lˣ) (M : Matrix J J K) (a : Kˣ)
    (hdet : M.det = (a : K))
    (ha : ∀ y, e ((↑t⁻¹ : L) * y) = M.mulVec (e y))
    (B : Set K) (hpos : μK B ≠ 0) (hfin : μK B ≠ ⊤) :
    distribHaarChar L t = distribHaarChar K a⁻¹ := by
  let ν := Measure.pi fun _ : J => μK
  let f (y : L) := (↑t⁻¹ : L) * y
  have hf : Measurable f := measurable_id.const_mul _
  have hm : Measurable M.mulVec := by
    apply Measurable.of_eval
    intro j
    exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _
  have hM : M.det ≠ 0 := hdet ▸ a.ne_zero
  have ha' : Units.mk0 M.det hM = a := Units.ext hdet
  have hleft : Measure.map (e ∘ f) μL = (distribHaarChar L t : ℝ≥0∞) • ν := by
    rw [← Measure.map_map e.measurable hf,
      show Measure.map f μL = distribHaarChar L t • μL by
        simpa only [f, add_zero, inv_inv] using map_affine_haar μL t⁻¹ 0,
      Measure.map_smul _ e.measurable.aemeasurable]
    exact congrArg (fun m : Measure (J → K) => (distribHaarChar L t : ℝ≥0∞) • m) he.map_eq
  have hright : Measure.map (e ∘ f) μL = (distribHaarChar K a⁻¹ : ℝ≥0∞) • ν := by
    rw [show e ∘ f = M.mulVec ∘ e from funext ha,
      ← Measure.map_map hm e.measurable, he.map_eq]
    change Measure.map (Matrix.toLin' M) ν = _
    rw [map_matrix_product_haar_eq_smul μK M hM, ha']
  let D : Set (J → K) := univ.pi fun _ => B
  have hDb : ν D = (μK B) ^ Fintype.card J := by
    simp [ν, D, Measure.pi_pi]
  have hD0 : ν D ≠ 0 := by rw [hDb]; exact pow_ne_zero _ hpos
  have hDtop : ν D ≠ ⊤ := by rw [hDb]; exact ENNReal.pow_ne_top hfin
  have hd := congrArg (fun m : Measure (J → K) => m D) (hleft.symm.trans hright)
  simp only [Measure.smul_apply, smul_eq_mul] at hd
  have hh := congrArg (fun z : ℝ≥0∞ => z * (ν D)⁻¹) hd
  rw [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hD0 hDtop, mul_one, mul_one] at hh
  exact ENNReal.coe_injective hh

end Modulus

#print axioms tracePivot_measurePreserving
#print axioms measurePreserving_pivotProduct
#print axioms haarModulus_eq_det_of_coordinates

end Liu.NonsplitTrace
