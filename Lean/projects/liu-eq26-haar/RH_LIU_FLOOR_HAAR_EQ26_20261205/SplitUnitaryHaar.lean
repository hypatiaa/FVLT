import LocalMatrixHaar
import FibreGaugeInvariance

/-! The actual vector–covector realization at a split finite place. -/

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.FloorHaar

variable {ι K : Type*} [Fintype ι] [DecidableEq ι]
  [NontriviallyNormedField K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableAdd₂ K]

omit [DecidableEq ι] [LocallyCompactSpace K] in
private theorem measurable_mulVec (A : Matrix ι ι K) : Measurable (A.mulVec) := by
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : ι → K => ∑ j, A i j * x j)
  exact Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).const_mul _

/-- On a split Hermitian space, a matrix acts on a vector and its inverse transpose
acts on the dual vector. -/
def splitUnitaryAction (A : (Matrix ι ι K)ˣ) : ((ι → K) × (ι → K)) ≃ᵐ ((ι → K) × (ι → K)) where
  toFun := Prod.map (A : Matrix ι ι K).mulVec ((↑A⁻¹ : Matrix ι ι K)ᵀ).mulVec
  invFun := Prod.map (↑A⁻¹ : Matrix ι ι K).mulVec ((A : Matrix ι ι K)ᵀ).mulVec
  left_inv x := by
    apply Prod.ext
    · change (↑A⁻¹ : Matrix ι ι K) *ᵥ ((A : Matrix ι ι K) *ᵥ x.1) = x.1
      rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
    · change (A : Matrix ι ι K)ᵀ *ᵥ ((↑A⁻¹ : Matrix ι ι K)ᵀ *ᵥ x.2) = x.2
      rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        transpose_one, one_mulVec]
  right_inv x := by
    apply Prod.ext
    · change (A : Matrix ι ι K) *ᵥ ((↑A⁻¹ : Matrix ι ι K) *ᵥ x.1) = x.1
      rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    · change (↑A⁻¹ : Matrix ι ι K)ᵀ *ᵥ ((A : Matrix ι ι K)ᵀ *ᵥ x.2) = x.2
      rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        transpose_one, one_mulVec]
  measurable_toFun := (measurable_mulVec _).prodMap (measurable_mulVec _)
  measurable_invFun := (measurable_mulVec _).prodMap (measurable_mulVec _)

omit [LocallyCompactSpace K] in
/-- The split norm is precisely the vector–covector pairing. -/
theorem splitUnitaryAction_preserves_norm (A : (Matrix ι ι K)ˣ) (z : (ι → K) × (ι → K)) :
    (splitUnitaryAction A z).1 ⬝ᵥ (splitUnitaryAction A z).2 = z.1 ⬝ᵥ z.2 := by
  change ((A : Matrix ι ι K) *ᵥ z.1) ⬝ᵥ ((↑A⁻¹ : Matrix ι ι K)ᵀ *ᵥ z.2) = z.1 ⬝ᵥ z.2
  rw [dotProduct_transpose_mulVec, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mulVec, dotProduct_comm]

/-- The vector and dual determinants have inverse local moduli, so the actual
split action preserves the original additive product Haar. -/
theorem splitUnitaryAction_preserves_haar (μ : Measure K) [μ.IsAddHaarMeasure]
    [Regular μ] [SigmaFinite μ] (A : (Matrix ι ι K)ˣ) :
    let ν := Measure.pi fun _ : ι => μ
    MeasurePreserving (splitUnitaryAction A) (ν.prod ν) (ν.prod ν) := by
  let ν := Measure.pi fun _ : ι => μ
  let d : Kˣ := Units.map (Matrix.detMonoidHom : Matrix ι ι K →* K) A
  let e : Kˣ := d⁻¹
  have hd : (d : K) = (A : Matrix ι ι K).det := rfl
  have he : (e : K) = ((↑A⁻¹ : Matrix ι ι K)ᵀ).det := by
    rw [det_transpose]
    exact congrArg (fun u : Kˣ => (u : K))
      ((Units.map (Matrix.detMonoidHom : Matrix ι ι K →* K)).map_inv A).symm
  have hA : (A : Matrix ι ι K).det ≠ 0 := hd ▸ d.ne_zero
  have hB : ((↑A⁻¹ : Matrix ι ι K)ᵀ).det ≠ 0 := he ▸ e.ne_zero
  have hAd : Units.mk0 (A : Matrix ι ι K).det hA = d := Units.ext hd.symm
  have hBe : Units.mk0 ((↑A⁻¹ : Matrix ι ι K)ᵀ).det hB = e := Units.ext he.symm
  refine ⟨(splitUnitaryAction A).measurable, ?_⟩
  change Measure.map (Prod.map (A : Matrix ι ι K).mulVec ((↑A⁻¹ : Matrix ι ι K)ᵀ).mulVec)
    (ν.prod ν) = ν.prod ν
  rw [← Measure.map_prod_map ν ν (measurable_mulVec _) (measurable_mulVec _)]
  change (Measure.map (toLin' (A : Matrix ι ι K)) ν).prod
    (Measure.map (toLin' ((↑A⁻¹ : Matrix ι ι K)ᵀ)) ν) = ν.prod ν
  rw [map_matrix_product_haar_eq_smul μ _ hA, map_matrix_product_haar_eq_smul μ _ hB,
    hAd, hBe, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← ENNReal.coe_mul,
    ← map_mul, show d⁻¹ * e⁻¹ = 1 by simp [e], map_one, ENNReal.coe_one, one_smul]

/-- Transport a weighted norm cylinder by the actual split unitary action. No Haar
invariance of a yet-unconstructed quotient measure is needed here. -/
theorem splitUnitary_weighted_cylinder [MeasurableMul₂ K]
    (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (A : (Matrix ι ι K)ˣ) (F : (ι → K) × (ι → K) → ℂ) (I : Set K) (hI : MeasurableSet I) :
    let ν := Measure.pi fun _ : ι => μ
    (∫ z in {z | z.1 ⬝ᵥ z.2 ∈ I}, F (splitUnitaryAction A z) ∂ν.prod ν) =
      ∫ z in {z | z.1 ⬝ᵥ z.2 ∈ I}, F z ∂ν.prod ν := by
  let Q (z : (ι → K) × (ι → K)) := z.1 ⬝ᵥ z.2
  have hQ : Measurable Q := by
    unfold Q dotProduct
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)
  exact weighted_norm_cylinder_transport (splitUnitaryAction A) (splitUnitaryAction_preserves_haar μ A)
    Q Q hQ hQ (splitUnitaryAction_preserves_norm A) F hI

#print axioms splitUnitaryAction_preserves_norm
#print axioms splitUnitaryAction_preserves_haar
#print axioms splitUnitary_weighted_cylinder

end Liu.FloorHaar
