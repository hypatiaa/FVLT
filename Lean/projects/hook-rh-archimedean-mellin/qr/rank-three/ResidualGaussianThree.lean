import QR2JointLaw
import GammaThree

/-! Splitting off the first column and passing to its two residual coordinates. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory HookRH.Archimedean
open scoped ENNReal Matrix

noncomputable section

namespace RelativeFock.QR3

abbrev Vec := Fin 3 → ℂ
abbrev UnitaryThree := Matrix.unitaryGroup (Fin 3) ℂ
abbrev Input := Vec × (Vec × Vec)

local instance : IsProbabilityMeasure complexGaussian := complexGaussian_probability

def gaussianColumn : Measure Vec :=
  Measure.pi fun _ : Fin 3 ↦ complexGaussian

instance : IsProbabilityMeasure gaussianColumn := by unfold gaussianColumn; infer_instance

def ginibreThree : Measure Input :=
  gaussianColumn.prod (gaussianColumn.prod gaussianColumn)

instance : IsProbabilityMeasure ginibreThree := by unfold ginibreThree; infer_instance

def tailPair (v : Vec) : ℂ × ℂ := (v 1, v 2)

theorem splitColumn_preserving :
    MeasurePreserving (fun v : Vec ↦ (tailPair v, v 0)) gaussianColumn
      (gaussianPair.prod complexGaussian) := by
  have h₃ := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ complexGaussian) 0
  have h₂ : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℂ))
      (Measure.pi (fun _ : Fin 2 ↦ complexGaussian)) gaussianPair :=
    measurePreserving_piFinTwo _
  exact measurePreserving_swap.comp ((MeasurePreserving.id complexGaussian).prod h₂ |>.comp h₃)

theorem tailPair_preserving : MeasurePreserving tailPair gaussianColumn gaussianPair :=
  measurePreserving_fst.comp splitColumn_preserving

def firstSquared (v : Vec) : ℝ :=
  squaredRadius (v 0) + squaredRadius (v 1) + squaredRadius (v 2)

theorem firstSquared_measurable : Measurable firstSquared := by
  unfold firstSquared
  exact ((squaredRadius_measurable.comp (measurable_pi_apply 0)).add
    (squaredRadius_measurable.comp (measurable_pi_apply 1))).add
    (squaredRadius_measurable.comp (measurable_pi_apply 2))

/-- The squared norm of the entire first column has shape three. -/
theorem firstSquared_law : Measure.map firstSquared gaussianColumn = gammaMeasure 3 1 := by
  let S : Vec → (ℂ × ℂ) × ℂ := fun v ↦ (tailPair v, v 0)
  let T : (ℂ × ℂ) × ℂ → ℝ × ℝ := Prod.map RelativeFock.firstSquared squaredRadius
  let A : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
  have hmS : Measurable S := splitColumn_preserving.measurable
  have hmT : Measurable T := RelativeFock.firstSquared_measurable.prodMap squaredRadius_measurable
  have hmA : Measurable A := measurable_fst.add measurable_snd
  have hTS : Measure.map T (gaussianPair.prod complexGaussian) =
      (gammaMeasure 2 1).prod (gammaMeasure 1 1) := by
    have h := (Measure.map_prod_map gaussianPair complexGaussian
      RelativeFock.firstSquared_measurable squaredRadius_measurable).symm
    simpa only [RelativeFock.firstSquared_law, complexGaussian_squaredRadius_map] using h
  have heq : firstSquared = A ∘ (T ∘ S) := by
    funext v
    change firstSquared v = RelativeFock.firstSquared (tailPair v) + squaredRadius (v 0)
    rw [RelativeFock.firstSquared_eq_sum]
    change squaredRadius (v 0) + squaredRadius (v 1) + squaredRadius (v 2) =
      squaredRadius (v 1) + squaredRadius (v 2) + squaredRadius (v 0)
    ring
  rw [heq, ← Measure.map_map hmA (hmT.comp hmS), ← Measure.map_map hmT hmS,
    splitColumn_preserving.map_eq, hTS]
  exact map_add_gamma_two_prod_gamma_one

/-- A measurable fibre map with the same pushforward in every fibre gives a product law. -/
theorem map_keep_first_of_fixed_law
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (ξ : Measure Z) [SFinite ν] [SFinite ξ]
    (f : X × Y → Z) (hf : Measurable f)
    (h : ∀ x, Measure.map (fun y ↦ f (x, y)) ν = ξ) :
    Measure.map (fun p ↦ (p.1, f p)) (μ.prod ν) = μ.prod ξ := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hpair : Measurable (fun p ↦ (p.1, f p)) := measurable_fst.prodMk hf
  rw [lintegral_map hF hpair]
  have hm : Measurable (fun p ↦ F (p.1, f p)) := hF.comp hpair
  rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro x
  have hFy : Measurable (fun z : Z ↦ F (x, z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hfy : Measurable (fun y : Y ↦ f (x, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hmap := lintegral_map (μ := ν) hFy hfy
  rw [h x] at hmap
  exact hmap.symm

def residualColumns (U : UnitaryThree) (yz : Vec × Vec) : GinibreTwoInput :=
  (tailPair (Matrix.mulVec (star U).val yz.1), tailPair (Matrix.mulVec (star U).val yz.2))

/-- Conditional on the chosen frame, the two residual columns remain independent
standard two-dimensional complex Gaussians. -/
theorem residualColumns_preserving (U : UnitaryThree)
    (hU : MeasurePreserving (Matrix.mulVec (star U).val) gaussianColumn gaussianColumn) :
    MeasurePreserving (residualColumns U) (gaussianColumn.prod gaussianColumn) ginibreTwo :=
  (tailPair_preserving.comp hU).prod (tailPair_preserving.comp hU)

end RelativeFock.QR3

#print axioms RelativeFock.QR3.firstSquared_law
#print axioms RelativeFock.QR3.map_keep_first_of_fixed_law
#print axioms RelativeFock.QR3.residualColumns_preserving
