import GaussianRotation
import GammaTwo
import QR2Geometry

/-! Joint squared-diagonal law for positive QR on the 2-by-2 complex Ginibre input. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open HookRH.QR2
open scoped ENNReal Matrix

noncomputable section

namespace RelativeFock

local instance : IsProbabilityMeasure complexGaussian := complexGaussian_probability

def gaussianPair : Measure (ℂ × ℂ) := complexGaussian.prod complexGaussian

instance : IsProbabilityMeasure gaussianPair := by unfold gaussianPair; infer_instance

/-- Two independent complex Gaussian columns, each storing two independent entries. -/
def ginibreTwo : Measure ((ℂ × ℂ) × (ℂ × ℂ)) := gaussianPair.prod gaussianPair

instance : IsProbabilityMeasure ginibreTwo := by unfold ginibreTwo; infer_instance

theorem pairVec_measurable : Measurable pairVec := by
  refine Measurable.of_eval fun i ↦ ?_
  fin_cases i
  · exact measurable_fst
  · exact measurable_snd

theorem pairVec_unitaryPair (U : Matrix.unitaryGroup (Fin 2) ℂ) (p : ℂ × ℂ) :
    pairVec (unitaryPair U p) = U.val *ᵥ pairVec p := by
  ext i
  fin_cases i <;> rfl

def firstSquared (x : ℂ × ℂ) : ℝ := radius (pairVec x) ^ 2

theorem firstSquared_eq_sum (x : ℂ × ℂ) :
    firstSquared x = squaredRadius x.1 + squaredRadius x.2 := by
  unfold firstSquared radius squaredRadius
  rw [Real.sq_sqrt (by positivity)]
  rfl

theorem firstSquared_measurable : Measurable firstSquared :=
  (continuous_radius.measurable.comp pairVec_measurable).pow_const _

theorem firstSquared_law : Measure.map firstSquared gaussianPair = gammaMeasure 2 1 := by
  have h := Measure.map_prod_map complexGaussian complexGaussian
    squaredRadius_measurable squaredRadius_measurable
  simp only [complexGaussian_squaredRadius_map] at h
  have hadd : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := by fun_prop
  unfold gaussianPair
  rw [show firstSquared = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map squaredRadius squaredRadius
      from funext firstSquared_eq_sum,
    ← Measure.map_map hadd (squaredRadius_measurable.prodMap squaredRadius_measurable), ← h]
  exact HookRH.Archimedean.map_add_gamma_one_prod_gamma_one

theorem ae_first_nonzero : ∀ᵐ x ∂gaussianPair, radius (pairVec x) ≠ 0 := by
  let := complexGaussian_no_atoms
  have h0 : ∀ᵐ z ∂complexGaussian, (z : ℂ) ≠ 0 := by rw [ae_iff]; simp
  have hfst : ∀ᵐ x ∂gaussianPair, (x.1 : ℂ) ≠ 0 :=
    (measurePreserving_fst (μ := complexGaussian) (ν := complexGaussian)).quasiMeasurePreserving.ae h0
  filter_upwards [hfst] with x hx
  have hpos : 0 < ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hx)) (sq_nonneg _)
  exact (Real.sqrt_pos.2 hpos).ne'

theorem residualLaw (x : ℂ × ℂ) (hx : radius (pairVec x) ≠ 0) :
    Measure.map (fun y ↦ residual (pairVec x) (pairVec y)) gaussianPair = complexGaussian := by
  let U : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨columns (first (pairVec x)) (companion (pairVec x)),
      columns_first_companion_mem_unitaryGroup (pairVec x) hx⟩
  have hpres := gaussianPair_unitary_preserving (star U)
  have hres : (fun y ↦ residual (pairVec x) (pairVec y)) = Prod.snd ∘ unitaryPair (star U) := by
    funext y
    exact (companion_adjoint_mulVec_one (pairVec x) (pairVec y)).symm
  rw [hres, ← Measure.map_map measurable_snd hpres.measurable, gaussianPair, hpres.map_eq]
  exact (measurePreserving_snd (μ := complexGaussian) (ν := complexGaussian)).map_eq

private theorem residual_fixed_measurable (x : ℂ × ℂ) :
    Measurable (fun y : ℂ × ℂ ↦ residual (pairVec x) (pairVec y)) := by
  let a := starRingEnd ℂ (companion (pairVec x) 0)
  let b := starRingEnd ℂ (companion (pairVec x) 1)
  change Measurable (fun y : ℂ × ℂ ↦ a * y.1 + b * y.2)
  exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)

theorem residualSquared_law (x : ℂ × ℂ) (hx : radius (pairVec x) ≠ 0) :
    Measure.map (fun y ↦ squaredRadius (residual (pairVec x) (pairVec y))) gaussianPair =
      gammaMeasure 1 1 := by
  let g : ℂ × ℂ → ℂ := fun y ↦ residual (pairVec x) (pairVec y)
  have hm : Measurable g := residual_fixed_measurable x
  have hg : Measure.map g gaussianPair = complexGaussian := residualLaw x hx
  calc
    _ = Measure.map squaredRadius (Measure.map g gaussianPair) :=
      (Measure.map_map squaredRadius_measurable hm).symm
    _ = _ := congrArg (Measure.map squaredRadius) hg |>.trans complexGaussian_squaredRadius_map

/-- Read the QR squared diagonal in Hook-RH's bottom-to-top order. -/
def qrRadii (p : (ℂ × ℂ) × (ℂ × ℂ)) : ℝ × ℝ :=
  (squaredRadius (residual (pairVec p.1) (pairVec p.2)), firstSquared p.1)

theorem qrRadii_measurable : Measurable qrRadii :=
  (squaredRadius_measurable.comp (measurable_residual.comp
    ((pairVec_measurable.comp measurable_fst).prodMk (pairVec_measurable.comp measurable_snd)))).prodMk
    (firstSquared_measurable.comp measurable_fst)

/-- The two actual squared diagonal entries are jointly independent with
laws Gamma(1,1) and Gamma(2,1), respectively. -/
theorem qrRadii_law :
    Measure.map qrRadii ginibreTwo = (gammaMeasure 1 1).prod (gammaMeasure 2 1) := by
  let : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure two_pos zero_lt_one
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hFm : Measurable (fun p ↦ F (qrRadii p)) := hF.comp qrRadii_measurable
  let G : ℝ → ℝ≥0∞ := fun a ↦ ∫⁻ t, F (t, a) ∂gammaMeasure 1 1
  have hFs : Measurable (fun p : ℝ × ℝ ↦ F (p.2, p.1)) := hF.comp measurable_swap
  have hGm : Measurable G := hFs.lintegral_prod_right'
  calc
    _ = ∫⁻ p, F (qrRadii p) ∂ginibreTwo := lintegral_map hF qrRadii_measurable
    _ = ∫⁻ x, ∫⁻ y, F (qrRadii (x, y)) ∂gaussianPair ∂gaussianPair :=
      lintegral_prod (fun p ↦ F (qrRadii p)) hFm.aemeasurable
    _ = ∫⁻ x, G (firstSquared x) ∂gaussianPair := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_first_nonzero] with x hx
      have hf : Measurable (fun t : ℝ ↦ F (t, firstSquared x)) :=
        hF.comp (measurable_id.prodMk measurable_const)
      have hm : Measurable (fun y : ℂ × ℂ ↦ squaredRadius (residual (pairVec x) (pairVec y))) :=
        squaredRadius_measurable.comp (residual_fixed_measurable x)
      have hmap := lintegral_map (μ := gaussianPair) hf hm
      rw [residualSquared_law x hx] at hmap
      exact hmap.symm
    _ = ∫⁻ a, G a ∂Measure.map firstSquared gaussianPair :=
      (lintegral_map hGm firstSquared_measurable).symm
    _ = ∫⁻ a, G a ∂gammaMeasure 2 1 :=
      congrArg (fun ν ↦ ∫⁻ a, G a ∂ν) firstSquared_law
    _ = _ := (lintegral_prod_symm' _ hF).symm

theorem regular_ae :
    ∀ᵐ p ∂ginibreTwo, radius (pairVec p.1) ≠ 0 ∧ residual (pairVec p.1) (pairVec p.2) ≠ 0 := by
  have hzero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have hg (a : ℝ) : ∀ᵐ t ∂gammaMeasure a 1, (t : ℝ) ≠ 0 :=
    (withDensity_absolutelyContinuous _ _) |>.ae_le hzero
  let : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure two_pos zero_lt_one
  have h₁ := (measurePreserving_fst (μ := gammaMeasure 1 1)
    (ν := gammaMeasure 2 1)).quasiMeasurePreserving.ae (hg 1)
  have h₂ := (measurePreserving_snd (μ := gammaMeasure 1 1)
    (ν := gammaMeasure 2 1)).quasiMeasurePreserving.ae (hg 2)
  have h : ∀ᵐ p ∂(gammaMeasure 1 1).prod (gammaMeasure 2 1),
      (p.1 : ℝ) ≠ 0 ∧ (p.2 : ℝ) ≠ 0 := h₁.and h₂
  rw [← qrRadii_law, ae_map_iff qrRadii_measurable.aemeasurable] at h
  · filter_upwards [h] with p hp
    exact ⟨fun hzero ↦ hp.2 (by simp [qrRadii, firstSquared, hzero]),
      fun hzero ↦ hp.1 (by simp [qrRadii, squaredRadius, hzero])⟩
  · exact ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst).compl.inter
      ((measurableSet_singleton (0 : ℝ)).preimage measurable_snd).compl

end RelativeFock

#print axioms RelativeFock.firstSquared_law
#print axioms RelativeFock.residualLaw
#print axioms RelativeFock.qrRadii_law
#print axioms RelativeFock.regular_ae
