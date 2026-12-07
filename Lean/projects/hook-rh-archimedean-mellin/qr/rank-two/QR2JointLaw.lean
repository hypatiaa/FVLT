import QR2DiagonalLaw
import UnitaryTwoCompact
import HaarTensorization

/-! The actual joint Haar and Gamma law of positive QR for a 2-by-2 complex Gaussian. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open HookRH.QR2 HookRH.Archimedean
open scoped Matrix

noncomputable section

namespace RelativeFock

abbrev GinibreTwoInput := (ℂ × ℂ) × (ℂ × ℂ)
abbrev UnitaryTwo := Matrix.unitaryGroup (Fin 2) ℂ

def qrAngular (p : GinibreTwoInput) : UnitaryTwo :=
  unitaryFactor (pairVec p.1, pairVec p.2)

theorem qrAngular_measurable : Measurable qrAngular :=
  measurable_unitaryFactor_subtype.comp
    ((pairVec_measurable.comp measurable_fst).prodMk (pairVec_measurable.comp measurable_snd))

def qrJoint (p : GinibreTwoInput) : UnitaryTwo × (ℝ × ℝ) :=
  (qrAngular p, qrRadii p)

theorem qrJoint_measurable : Measurable qrJoint := qrAngular_measurable.prodMk qrRadii_measurable

theorem qrRadii_eq_squared_diagonal (p : GinibreTwoInput) :
    let R := rFactor (pairVec p.1) (pairVec p.2)
    qrRadii p = (‖R 1 1‖ ^ 2, ‖R 0 0‖ ^ 2) := by
  simp [rFactor, qrRadii, squaredRadius, firstSquared, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (radius_nonneg _)]

/-- Almost surely these are the positive-diagonal QR coordinates of the same
matrix whose four entries have the standard complex Gaussian density. -/
theorem qrJoint_is_positive_qr_ae :
    ∀ᵐ p ∂ginibreTwo,
      (qrJoint p).1.val * rFactor (pairVec p.1) (pairVec p.2) =
        columns (pairVec p.1) (pairVec p.2) ∧
      0 < radius (pairVec p.1) ∧ 0 < ‖residual (pairVec p.1) (pairVec p.2)‖ := by
  filter_upwards [regular_ae] with p hp
  refine ⟨?_, lt_of_le_of_ne (radius_nonneg _) hp.1.symm, norm_pos_iff.mpr hp.2⟩
  change (unitaryFactor (pairVec p.1, pairVec p.2)).val * _ = _
  rw [unitaryFactor_val_of_regular _ _ hp.1 hp.2]
  exact qFactor_mul_rFactor _ _ hp.1 hp.2

private def rotateInput (U : UnitaryTwo) (p : GinibreTwoInput) : GinibreTwoInput :=
  (unitaryPair U p.1, unitaryPair U p.2)

private theorem rotateInput_preserving (U : UnitaryTwo) :
    MeasurePreserving (rotateInput U) ginibreTwo ginibreTwo := by
  have h : MeasurePreserving (unitaryPair U) gaussianPair gaussianPair :=
    gaussianPair_unitary_preserving U
  exact h.prod h

private def rotateOutput (U : UnitaryTwo) (p : UnitaryTwo × (ℝ × ℝ)) :
    UnitaryTwo × (ℝ × ℝ) :=
  (U * p.1, p.2)

private theorem rotateOutput_measurable (U : UnitaryTwo) : Measurable (rotateOutput U) := by
  have h : Continuous (fun V : UnitaryTwo ↦ U * V) := continuous_const.mul continuous_id
  exact (h.measurable.comp measurable_fst).prodMk measurable_snd

private theorem qrJoint_equivariant (U : UnitaryTwo) :
    qrJoint ∘ rotateInput U =ᵐ[ginibreTwo] rotateOutput U ∘ qrJoint := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.property
  filter_upwards [regular_ae] with p hp
  change qrJoint (rotateInput U p) = rotateOutput U (qrJoint p)
  unfold qrJoint rotateInput rotateOutput qrAngular qrRadii firstSquared squaredRadius
  simp only [pairVec_unitaryPair]
  rw [unitaryFactor_mulVec_unitary U _ _ hp.1 hp.2, radius_mulVec_unitary _ hU,
    residual_norm_mulVec_unitary _ hU _ _ hp.1]

/-- The actual joint probability law for the 2-by-2 complex Ginibre QR
factorization: independent Haar U(2), lower squared pivot Gamma(1,1), and
upper squared pivot Gamma(2,1). The only exceptional inputs have measure zero. -/
theorem qr2_joint_haar_gamma :
    Measure.map qrJoint ginibreTwo =
      (haarProb UnitaryTwo).prod ((gammaMeasure 1 1).prod (gammaMeasure 2 1)) := by
  let μ := Measure.map qrJoint ginibreTwo
  let : IsFiniteMeasure μ := ginibreTwo.isFiniteMeasure_map qrJoint
  have hleft (U : UnitaryTwo) : Measure.map (rotateOutput U) μ = μ := by
    change Measure.map (rotateOutput U) (Measure.map qrJoint ginibreTwo) = _
    rw [Measure.map_map (rotateOutput_measurable U) qrJoint_measurable,
      Measure.map_congr (qrJoint_equivariant U).symm,
      ← Measure.map_map qrJoint_measurable (rotateInput_preserving U).measurable,
      (rotateInput_preserving U).map_eq]
  have hf := eq_haarProb_prod_map_snd_of_leftInvariant UnitaryTwo μ hleft
  have hsnd : Measure.map Prod.snd μ = (gammaMeasure 1 1).prod (gammaMeasure 2 1) := by
    change Measure.map Prod.snd (Measure.map qrJoint ginibreTwo) = _
    rw [Measure.map_map measurable_snd qrJoint_measurable]
    exact qrRadii_law
  rwa [hsnd] at hf

end RelativeFock

#print axioms RelativeFock.qrJoint_is_positive_qr_ae
#print axioms RelativeFock.qrRadii_eq_squared_diagonal
#print axioms RelativeFock.qr2_joint_haar_gamma
