import GaussianRadius
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Unitary invariance of the product of two actual complex Gaussian measures. -/

open MeasureTheory MeasureTheory.Measure WithLp
open scoped ENNReal

noncomputable section

namespace RelativeFock

private theorem preserves_density {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (d : E → ℝ≥0∞) (hd : Measurable d) {T : E → E} (hT : MeasurePreserving T μ μ)
    (hinv : ∀ x, d (T x) = d x) :
    MeasurePreserving T (μ.withDensity d) (μ.withDensity d) := by
  refine ⟨hT.measurable, Measure.ext_of_lintegral _ fun F hF ↦ ?_⟩
  have hcomp : Measurable (fun x ↦ F (T x)) := hF.comp hT.measurable
  rw [lintegral_map hF hT.measurable, lintegral_withDensity_eq_lintegral_mul μ hd hcomp,
    lintegral_withDensity_eq_lintegral_mul μ hd hF]
  have h := (lintegral_map (μ := μ) (hd.mul hF) hT.measurable).symm
  rw [hT.map_eq] at h
  simpa only [Pi.mul_apply, hinv] using h

private def pairDensity (p : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (complexGaussianDensity p.1) * ENNReal.ofReal (complexGaussianDensity p.2)

private theorem pairDensity_measurable : Measurable pairDensity := by
  unfold pairDensity complexGaussianDensity
  fun_prop

private theorem gaussianProd_eq_density :
    complexGaussian.prod complexGaussian = (volume : Measure (ℂ × ℂ)).withDensity pairDensity := by
  have hd : Measurable (fun z ↦ ENNReal.ofReal (complexGaussianDensity z)) := by
    unfold complexGaussianDensity
    fun_prop
  rw [complexGaussian, prod_withDensity hd hd, Measure.volume_eq_prod]
  rfl

private theorem pairDensity_eq_norm (x : WithLp 2 (ℂ × ℂ)) :
    pairDensity (ofLp x) = ENNReal.ofReal ((Real.pi)⁻¹ ^ 2 * Real.exp (-‖x‖ ^ 2)) := by
  unfold pairDensity complexGaussianDensity
  rw [← ENNReal.ofReal_mul (by positivity), WithLp.prod_norm_sq_eq_of_L2,
    neg_add, Real.exp_add]
  congr 1
  change _ = Real.pi⁻¹ ^ 2 * (Real.exp (-‖(ofLp x).1‖ ^ 2) * Real.exp (-‖(ofLp x).2‖ ^ 2))
  ring

/-- Every complex linear isometry on the Euclidean pair preserves the product
law in its raw complex coordinates. -/
theorem gaussianPair_isometry_preserving
    (e : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ)) :
    MeasurePreserving (fun p : ℂ × ℂ ↦ ofLp (e (toLp 2 p)))
      (complexGaussian.prod complexGaussian) (complexGaussian.prod complexGaussian) := by
  let eR : WithLp 2 (ℂ × ℂ) ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
    { toLinearEquiv := e.toLinearEquiv.restrictScalars ℝ, norm_map' := e.norm_map }
  have hv : MeasurePreserving (fun p : ℂ × ℂ ↦ ofLp (e (toLp 2 p))) := by
    exact (WithLp.volume_preserving_ofLp ℂ ℂ).comp
      (eR.measurePreserving.comp (WithLp.volume_preserving_toLp ℂ ℂ))
  rw [gaussianProd_eq_density]
  apply preserves_density _ _ pairDensity_measurable hv
  intro p
  rw [pairDensity_eq_norm, e.norm_map]
  exact (pairDensity_eq_norm (toLp 2 p)).symm

private def pairIso : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] WithLp 2 (ℂ × ℂ) where
  toLinearEquiv :=
    (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).trans
      ((LinearEquiv.piFinTwo ℂ (fun _ : Fin 2 ↦ ℂ)).trans
        (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).symm)
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rfl

def pairVec (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]

private theorem pairIso_symm_apply (p : ℂ × ℂ) :
    pairIso.symm (toLp 2 p) = toLp 2 (pairVec p) := by
  apply pairIso.injective
  rw [pairIso.apply_symm_apply]
  rfl

def unitaryPair (U : Matrix.unitaryGroup (Fin 2) ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let w := Matrix.mulVec (U : Matrix (Fin 2) (Fin 2) ℂ) (pairVec p)
  (w 0, w 1)

/-- Any fixed 2-by-2 unitary change of coordinates preserves the actual
standard two-dimensional complex Gaussian. -/
theorem gaussianPair_unitary_preserving (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    MeasurePreserving (unitaryPair U)
      (complexGaussian.prod complexGaussian) (complexGaussian.prod complexGaussian) := by
  let φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
  let u := Unitary.map
    { toFun := φ, map_one' := map_one φ, map_mul' := map_mul φ, map_star' := map_star φ } U
  let e := pairIso.symm.trans ((Unitary.linearIsometryEquiv u).trans pairIso)
  have h := gaussianPair_isometry_preserving e
  suffices heq : (fun p : ℂ × ℂ ↦ ofLp (e (toLp 2 p))) = unitaryPair U by rwa [heq] at h
  funext p
  change ofLp (pairIso ((Unitary.linearIsometryEquiv u) (pairIso.symm (toLp 2 p)))) = _
  rw [pairIso_symm_apply]
  rfl

end RelativeFock

#print axioms RelativeFock.gaussianPair_isometry_preserving
#print axioms RelativeFock.gaussianPair_unitary_preserving
