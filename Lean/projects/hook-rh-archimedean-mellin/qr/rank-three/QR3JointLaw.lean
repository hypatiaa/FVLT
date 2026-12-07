import QR3Block
import GaussianPiRotation
import PositiveQR
import UnitaryThreeCompact

/-! The actual joint Haar–Gamma law at rank three, via a measurable residual frame. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open HookRH.QR3 HookRH.Archimedean
open scoped Matrix

noncomputable section

namespace RelativeFock.QR3

theorem rotateColumn_measurable : Measurable (fun p : Vec × Vec ↦ rotateColumn p.1 p.2) := by
  have hF : Measurable (fun p : Vec × Vec ↦ (frame p.1).val) :=
    measurable_subtype_coe.comp (measurable_frame.comp measurable_fst)
  refine Measurable.of_eval fun i ↦ ?_
  change Measurable (fun p : Vec × Vec ↦ ∑ j : Fin 3, star ((frame p.1).val j i) * p.2 j)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hrow : Measurable (fun p : Vec × Vec ↦ (frame p.1).val j) :=
    (measurable_pi_apply j).comp hF
  have hentry : Measurable (fun p : Vec × Vec ↦ (frame p.1).val j i) :=
    (measurable_pi_apply i).comp hrow
  exact (Complex.continuous_conj.measurable.comp hentry).mul
    ((measurable_pi_apply j).comp measurable_snd)

theorem residualInput_measurable : Measurable residualInput := by
  have h₁ : Measurable (fun p : Input ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have h₂ : Measurable (fun p : Input ↦ (p.1, p.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hTail : Measurable (fun p : Vec × Vec ↦ tailPair (rotateColumn p.1 p.2)) :=
    tailPair_preserving.measurable.comp rotateColumn_measurable
  let a : Input → ℂ × ℂ := (fun p : Vec × Vec ↦ tailPair (rotateColumn p.1 p.2)) ∘
    (fun p : Input ↦ (p.1, p.2.1))
  let b : Input → ℂ × ℂ := (fun p : Vec × Vec ↦ tailPair (rotateColumn p.1 p.2)) ∘
    (fun p : Input ↦ (p.1, p.2.2))
  have ha : Measurable a := hTail.comp h₁
  have hb : Measurable b := hTail.comp h₂
  have heq : residualInput = fun p ↦ (a p, b p) := rfl
  rw [heq]
  exact ha.prodMk hb

/-- For each fixed first column, the two residual columns have the rank-two
Ginibre input law in its chosen orthogonal frame. -/
theorem residualInput_given_first (x : Vec) :
    MeasurePreserving (fun yz ↦ residualInput (x, yz))
      (gaussianColumn.prod gaussianColumn) ginibreTwo :=
  residualColumns_preserving (frame x) (gaussianPi_unitary_preserving (star (frame x)))

/-- The conditional residual QR law, including its angular coordinate. -/
theorem residualJoint_given_first (x : Vec) :
    Measure.map (fun yz ↦ qrJoint (residualInput (x, yz))) (gaussianColumn.prod gaussianColumn) =
      (haarProb UnitaryTwo).prod ((gammaMeasure 1 1).prod (gammaMeasure 2 1)) := by
  have h := residualInput_given_first x
  change Measure.map (qrJoint ∘ fun yz ↦ residualInput (x, yz)) _ = _
  rw [← Measure.map_map qrJoint_measurable h.measurable, h.map_eq]
  exact qr2_joint_haar_gamma

/-- The rank-two residual input is independent of the original first column. -/
theorem first_residual_product_law :
    Measure.map (fun p ↦ (p.1, residualInput p)) ginibreThree =
      gaussianColumn.prod ginibreTwo :=
  map_keep_first_of_fixed_law gaussianColumn (gaussianColumn.prod gaussianColumn) ginibreTwo
    residualInput residualInput_measurable (fun x ↦ (residualInput_given_first x).map_eq)

theorem residualInput_preserving :
    MeasurePreserving residualInput ginibreThree ginibreTwo :=
  measurePreserving_snd.comp ⟨measurable_fst.prodMk residualInput_measurable, first_residual_product_law⟩

theorem angular_measurable : Measurable angular := by
  let L : Input → UnitaryThree := fun p ↦ liftUnitary (qrAngular (residualInput p))
  have hL : Measurable L :=
    liftUnitary_measurable.comp (qrAngular_measurable.comp residualInput_measurable)
  have hF' : Measurable (fun p : Input ↦ frame p.1) := measurable_frame.comp measurable_fst
  have hentry (g : Input → UnitaryThree) (hg : Measurable g) (i j : Fin 3) :
      Measurable (fun p ↦ (g p).val i j) := by
    have hm : Measurable (fun p ↦ (g p).val) := measurable_subtype_coe.comp hg
    have hrow : Measurable (fun p ↦ (g p).val i) := (measurable_pi_apply i).comp hm
    exact (measurable_pi_apply j).comp hrow
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun p : Input ↦ ∑ k, (frame p.1).val i k * (L p).val k j)
  exact Finset.measurable_sum _ fun k _ ↦ (hentry (fun p ↦ frame p.1) hF' i k).mul
    (hentry L hL k j)

theorem radii_measurable : Measurable radii :=
  (qrRadii_measurable.comp residualInput_measurable).prodMk
    (firstSquared_measurable.comp measurable_fst)

theorem regular_ae : ∀ᵐ p ∂ginibreThree, Regular p := by
  have h0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  have h₃ : ∀ᵐ t ∂gammaMeasure 3 1, (t : ℝ) ≠ 0 :=
    (withDensity_absolutelyContinuous _ _) |>.ae_le h0
  have h₃mp : MeasurePreserving firstSquared gaussianColumn (gammaMeasure 3 1) :=
    ⟨firstSquared_measurable, firstSquared_law⟩
  have hFirst : ∀ᵐ p ∂ginibreThree, firstSquared p.1 ≠ 0 :=
    (h₃mp.comp (measurePreserving_fst (μ := gaussianColumn)
      (ν := gaussianColumn.prod gaussianColumn))).quasiMeasurePreserving.ae h₃
  have hTail := residualInput_preserving.quasiMeasurePreserving.ae RelativeFock.regular_ae
  filter_upwards [hFirst, hTail] with p hp ht
  refine ⟨?_, ht⟩
  intro hz
  exact hp (by rw [← radius3_sq, hz]; simp)

/-- The constructed factors are the positive-diagonal QR factors of the
original Gaussian matrix on a set of full measure. -/
theorem positiveQR_ae : ∀ᵐ p ∂ginibreThree,
    (angular p).val * triangular p = columns p.1 p.2.1 p.2.2 ∧
      (triangular p).IsUpperTriangular ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ triangular p i i = (r : ℂ) := by
  filter_upwards [regular_ae] with p hp
  exact ⟨angular_mul_triangular p hp, triangular_isUpper p, triangular_diag_pos p hp⟩

theorem radii_law :
    Measure.map radii ginibreThree =
      ((gammaMeasure 1 1).prod (gammaMeasure 2 1)).prod (gammaMeasure 3 1) := by
  let : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure zero_lt_one zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure 2 1) :=
    isProbabilityMeasure_gammaMeasure two_pos zero_lt_one
  let : IsProbabilityMeasure (gammaMeasure 3 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) zero_lt_one
  have h₁ : MeasurePreserving (fun p ↦ (p.1, residualInput p)) ginibreThree
      (gaussianColumn.prod ginibreTwo) :=
    ⟨measurable_fst.prodMk residualInput_measurable, first_residual_product_law⟩
  have h₂ : MeasurePreserving firstSquared gaussianColumn (gammaMeasure 3 1) :=
    ⟨firstSquared_measurable, firstSquared_law⟩
  have h₃ : MeasurePreserving qrRadii ginibreTwo ((gammaMeasure 1 1).prod (gammaMeasure 2 1)) :=
    ⟨qrRadii_measurable, qrRadii_law⟩
  exact (measurePreserving_swap.comp ((h₂.prod h₃).comp h₁)).map_eq

def joint (p : Input) : UnitaryThree × ((ℝ × ℝ) × ℝ) := (angular p, radii p)

theorem joint_measurable : Measurable joint := angular_measurable.prodMk radii_measurable

private def rotateInput (U : UnitaryThree) (p : Input) : Input :=
  let M := Matrix.mulVec U.val
  (M p.1, M p.2.1, M p.2.2)

private theorem rotateInput_preserving (U : UnitaryThree) :
    MeasurePreserving (rotateInput U) ginibreThree ginibreThree := by
  have h : MeasurePreserving (Matrix.mulVec U.val) gaussianColumn gaussianColumn :=
    gaussianPi_unitary_preserving U
  exact h.prod (h.prod h)

private def rotateOutput (U : UnitaryThree) (p : UnitaryThree × ((ℝ × ℝ) × ℝ)) :
    UnitaryThree × ((ℝ × ℝ) × ℝ) := (U * p.1, p.2)

private theorem rotateOutput_measurable (U : UnitaryThree) : Measurable (rotateOutput U) := by
  have h : Continuous (fun V : UnitaryThree ↦ U * V) := continuous_const.mul continuous_id
  exact (h.measurable.comp measurable_fst).prodMk measurable_snd

private theorem joint_equivariant (U : UnitaryThree) :
    joint ∘ rotateInput U =ᵐ[ginibreThree] rotateOutput U ∘ joint := by
  have hp' := (rotateInput_preserving U).quasiMeasurePreserving.ae regular_ae
  filter_upwards [regular_ae, hp'] with p hp hreg
  have hprod :
      (angular (rotateInput U p)).val * triangular (rotateInput U p) =
        (U * angular p).val * triangular p := by
    rw [angular_mul_triangular _ hreg]
    change columns (U.val *ᵥ p.1) (U.val *ᵥ p.2.1) (U.val *ᵥ p.2.2) =
      (U.val * (angular p).val) * triangular p
    rw [← mul_columns, mul_assoc, angular_mul_triangular p hp]
  obtain ⟨hQ, hR⟩ := HookRH.QR.positive_qr_unique
    (angular (rotateInput U p)).property (U * angular p).property
    (triangular_isUpper _) (triangular_isUpper _)
    (triangular_diag_pos _ hreg) (triangular_diag_pos p hp) hprod
  change (angular (rotateInput U p), radii (rotateInput U p)) = (U * angular p, radii p)
  rw [Subtype.ext hQ, radii_eq_diagonal, radii_eq_diagonal, hR]

/-- The rank-three Gaussian positive-QR law. Squared pivots are in bottom-to-top
order, with respective independent shapes one, two, three, all at rate one. -/
theorem qr3_joint_haar_gamma :
    Measure.map joint ginibreThree =
      (haarProb UnitaryThree).prod
        (((gammaMeasure 1 1).prod (gammaMeasure 2 1)).prod (gammaMeasure 3 1)) := by
  let μ := Measure.map joint ginibreThree
  let : IsFiniteMeasure μ := ginibreThree.isFiniteMeasure_map joint
  have hleft (U : UnitaryThree) : Measure.map (rotateOutput U) μ = μ := by
    change Measure.map (rotateOutput U) (Measure.map joint ginibreThree) = _
    rw [Measure.map_map (rotateOutput_measurable U) joint_measurable,
      Measure.map_congr (joint_equivariant U).symm,
      ← Measure.map_map joint_measurable (rotateInput_preserving U).measurable,
      (rotateInput_preserving U).map_eq]
  have h := eq_haarProb_prod_map_snd_of_leftInvariant UnitaryThree μ hleft
  have hS : Measure.map Prod.snd μ =
      ((gammaMeasure 1 1).prod (gammaMeasure 2 1)).prod (gammaMeasure 3 1) := by
    change Measure.map Prod.snd (Measure.map joint ginibreThree) = _
    rw [Measure.map_map measurable_snd joint_measurable]
    exact radii_law
  rwa [hS] at h

end RelativeFock.QR3

#print axioms RelativeFock.QR3.residualInput_given_first
#print axioms RelativeFock.QR3.residualJoint_given_first
#print axioms RelativeFock.QR3.first_residual_product_law
#print axioms RelativeFock.QR3.regular_ae
#print axioms RelativeFock.QR3.positiveQR_ae
#print axioms RelativeFock.QR3.radii_law
#print axioms RelativeFock.QR3.qr3_joint_haar_gamma
