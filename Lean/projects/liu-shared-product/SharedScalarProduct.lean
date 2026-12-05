import AlgebraicScalar
import ProductFloorCore

/-! The product formula on Liu's one shared complex scalar. -/

namespace LiuSharedProduct

open LiuTierA.MixedGram NumberField

/-- A full automorphism-orbit height bound constructs a coefficient field,
the original scalar in that field, and its normalized product formula. -/
theorem exists_product_formula_of_log_orbit_bound {α : ℂ} (hα : α ≠ 0) {H : ℝ}
    (h : ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ α‖ ≤ H) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (x : F)
      (S : Finset (FinitePlace F)),
      (x : ℂ) = α ∧ x ≠ 0 ∧ (placeFormula S).HoldsAt x := by
  have hnorm (σ : ℂ ≃+* ℂ) : ‖σ α‖ ≤ Real.exp H := by
    have hpos : 0 < ‖σ α‖ := norm_pos_iff.mpr (by simpa using hα)
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr (h σ)
  obtain ⟨F, hF, hx⟩ := exists_numberField_of_bounded_complex_automorphisms hnorm
  let x : F := ⟨α, hx⟩
  have hxne : x ≠ 0 := by
    intro he
    exact hα (congrArg Subtype.val he)
  exact ⟨F, hF, x, finiteSupport hxne, rfl, hxne,
    placeFormula_holdsAt _ hxne (mulSupport_subset_finiteSupport hxne)⟩

variable {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]

/-- Apply the field construction to exactly the scalar of §23 for the
untwisted mixed Gram matrix and the two common height multipliers. -/
theorem exists_product_formula_for_cleared_complex_det
    (G1 : Matrix (J ⊕ K) (J ⊕ K) ℂ) (gammaMultiplier ratioMultiplier : ℂ)
    (hG1 : G1.det ≠ 0) (hGamma : gammaMultiplier ≠ 0) (hRatio : ratioMultiplier ≠ 0)
    {H : ℝ} (h : ∀ σ : ℂ ≃+* ℂ,
      Real.log ‖σ (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G1.det)‖ ≤ H) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (x : F)
      (S : Finset (FinitePlace F)),
      (x : ℂ) = gammaMultiplier ^ Fintype.card K * ratioMultiplier * G1.det ∧
      x ≠ 0 ∧ (placeFormula S).HoldsAt x :=
  exists_product_formula_of_log_orbit_bound
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hGamma) hRatio) hG1) h

/-- The three archimedean measurements in §23 give the full orbit bound.
The determinant estimate is the squared mixed-Gram estimate. The
two multipliers are independent of the automorphism. -/
theorem cleared_complex_det_orbit_bound
    (G1 : Matrix (J ⊕ K) (J ⊕ K) ℂ) (gammaMultiplier ratioMultiplier : ℂ)
    (hG1 : G1.det ≠ 0) (hGamma : gammaMultiplier ≠ 0) (hRatio : ratioMultiplier ≠ 0)
    {c bshort aGamma aZ : ℝ}
    (hMixed : ∀ σ : ℂ ≃+* ℂ,
      ‖σ G1.det‖ ^ 2 ≤ Real.exp (2 * (c + (Fintype.card K : ℝ) * bshort)))
    (hGammaArch : ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ gammaMultiplier‖ ≤ aGamma)
    (hRatioArch : ∀ σ : ℂ ≃+* ℂ, Real.log ‖σ ratioMultiplier‖ ≤ aZ)
    (σ : ℂ ≃+* ℂ) :
    Real.log ‖σ (gammaMultiplier ^ Fintype.card K * ratioMultiplier * G1.det)‖ ≤
      (Fintype.card K : ℝ) * aGamma + aZ + (c + (Fintype.card K : ℝ) * bshort) := by
  have hGn : 0 < ‖σ G1.det‖ := norm_pos_iff.mpr (σ.map_ne_zero_iff.mpr hG1)
  have hGam : ‖σ gammaMultiplier‖ ≠ 0 :=
    (norm_pos_iff.mpr (σ.map_ne_zero_iff.mpr hGamma)).ne'
  have hRat : ‖σ ratioMultiplier‖ ≠ 0 :=
    (norm_pos_iff.mpr (σ.map_ne_zero_iff.mpr hRatio)).ne'
  have hG := Real.log_le_log (pow_pos hGn 2) (hMixed σ)
  rw [Real.log_pow, Real.log_exp] at hG
  norm_num at hG
  have hDet : Real.log ‖σ G1.det‖ ≤ c + (Fintype.card K : ℝ) * bshort := by linarith
  rw [map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow,
    Real.log_mul (mul_ne_zero (pow_ne_zero _ hGam) hRat) hGn.ne',
    Real.log_mul (pow_ne_zero _ hGam) hRat, Real.log_pow]
  exact add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hGammaArch σ) (Nat.cast_nonneg _)) (hRatioArch σ)) hDet

end LiuSharedProduct

#print axioms LiuSharedProduct.exists_product_formula_of_log_orbit_bound
#print axioms LiuSharedProduct.exists_product_formula_for_cleared_complex_det
#print axioms LiuSharedProduct.cleared_complex_det_orbit_bound
