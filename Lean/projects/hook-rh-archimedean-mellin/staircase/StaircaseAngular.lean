import StaircaseQRMellin
import AllRankUnitaryCompact
import HaarTensorization
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Group.Matrix

/-! The staircase angular weight is continuous and has a finite, strictly positive Haar integral. -/

open MeasureTheory MeasureTheory.Measure HookRH.Archimedean

noncomputable section

namespace RelativeFock

variable {f n : ℕ}

abbrev UnitaryAtPlaces (f q : ℕ) := Fin f → Matrix.unitaryGroup (Fin q) ℂ

private local instance matrix_secondCountable (q : ℕ) :
    SecondCountableTopology (Matrix (Fin q) (Fin q) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin q → Fin q → ℂ))

private local instance unitary_secondCountable (q : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin q) ℂ) := by
  exact Topology.IsEmbedding.secondCountableTopology
    (f := fun U : Matrix.unitaryGroup (Fin q) ℂ => U.val)
    ⟨⟨rfl⟩, Subtype.val_injective⟩

private local instance unitary_borelSpace (q : ℕ) :
    BorelSpace (Matrix.unitaryGroup (Fin q) ℂ) :=
  inferInstanceAs (BorelSpace
    {A : Matrix (Fin q) (Fin q) ℂ // A ∈ Matrix.unitaryGroup (Fin q) ℂ})

/-- Forget the unitary constraint independently at each place. -/
def unitaryAtPlacesVal (U : UnitaryAtPlaces f (n + 1)) : FockConfig f (n + 1) :=
  fun v => (U v).val

theorem unitaryAtPlacesVal_continuous :
    Continuous (unitaryAtPlacesVal (f := f) (n := n)) := by
  have hval : Continuous (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ => U.val) :=
    continuous_subtype_val
  exact continuous_pi fun v => hval.comp (continuous_apply v)

theorem unitaryAtPlacesVal_measurable :
    Measurable (unitaryAtPlacesVal (f := f) (n := n)) := by
  apply Measurable.of_eval
  intro v
  exact measurable_subtype_coe.comp (measurable_pi_apply v)

/-- Independent normalized Haar variables, viewed as ambient matrix configurations. -/
def haarAngularLaw (f n : ℕ) : Measure (FockConfig f (n + 1)) :=
  Measure.map unitaryAtPlacesVal
    (Measure.pi fun _ : Fin f => haarProb (Matrix.unitaryGroup (Fin (n + 1)) ℂ))

instance haarAngularLaw_isProbabilityMeasure : IsProbabilityMeasure (haarAngularLaw f n) := by
  unfold haarAngularLaw
  infer_instance

private theorem continuous_leadingBlock {h : ℕ} (hh : h ≤ n + 1) :
    Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => leadingBlock A hh) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (continuous_apply (Fin.castLE hh j)).comp (continuous_apply (Fin.castLE hh i))

private theorem staircasePoly_continuous (B D : ℕ) :
    Continuous (fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => staircasePoly A B D) := by
  have hdet (q : ℕ) : Continuous (fun A : Matrix (Fin q) (Fin q) ℂ => A.det) := by
    fun_prop
  unfold staircasePoly
  apply ((hdet (n + 1)).pow B).mul
  exact continuous_finsetProd _ fun j _ =>
    ((hdet _).comp (continuous_leadingBlock (Nat.succ_le_of_lt j.isLt))).pow D

private theorem staircasePoly_one (B D : ℕ) :
    staircasePoly (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) B D = 1 := by
  simp [staircasePoly, leadingBlock, Matrix.submatrix_one _ (Fin.castLE_injective _)]

theorem staircaseAtPlaces_continuous (B Δ : ℕ) :
    Continuous (staircaseAtPlaces (f := f) (n := n) B Δ) := by
  unfold staircaseAtPlaces
  exact continuous_finsetProd _ fun v _ =>
    (staircasePoly_continuous B (Δ - 1)).comp (continuous_apply v)

theorem staircaseAtPlaces_measurable (B Δ : ℕ) :
    Measurable (staircaseAtPlaces (f := f) (n := n) B Δ) :=
  (staircaseAtPlaces_continuous B Δ).measurable

theorem staircaseWeight_continuous (B Δ : ℕ) :
    Continuous (fun A : FockConfig f (n + 1) => ‖staircaseAtPlaces B Δ A‖ ^ 2) :=
  (staircaseAtPlaces_continuous B Δ).norm.pow 2

theorem staircaseWeight_measurable (B Δ : ℕ) :
    Measurable (fun A : FockConfig f (n + 1) => ‖staircaseAtPlaces B Δ A‖ ^ 2) :=
  (staircaseWeight_continuous B Δ).measurable

theorem staircaseWeight_one (B Δ : ℕ) :
    ‖staircaseAtPlaces B Δ (fun _ : Fin f => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ))‖
      ^ 2 = 1 := by
  simp only [staircaseAtPlaces, staircasePoly_one, Finset.prod_const_one, norm_one, one_pow]

theorem staircaseWeight_integrable (B Δ : ℕ) :
    Integrable (fun A => ‖staircaseAtPlaces B Δ A‖ ^ 2) (haarAngularLaw f n) := by
  apply (integrable_map_measure (staircaseWeight_measurable B Δ).aestronglyMeasurable
    unitaryAtPlacesVal_measurable.aemeasurable).mpr
  exact ((staircaseWeight_continuous B Δ).comp
    unitaryAtPlacesVal_continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem staircaseWeight_integral_pos (B Δ : ℕ) :
    0 < ∫ A, ‖staircaseAtPlaces B Δ A‖ ^ 2 ∂haarAngularLaw f n := by
  unfold haarAngularLaw
  rw [integral_map unitaryAtPlacesVal_measurable.aemeasurable
    (staircaseWeight_measurable B Δ).aestronglyMeasurable]
  have hcont : Continuous (fun U : UnitaryAtPlaces f (n + 1) =>
      ‖staircaseAtPlaces B Δ (unitaryAtPlacesVal U)‖ ^ 2) :=
    (staircaseWeight_continuous B Δ).comp unitaryAtPlacesVal_continuous
  refine integral_pos_of_integrable_nonneg_nonzero (x := (1 : UnitaryAtPlaces f (n + 1)))
    hcont (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => sq_nonneg _) ?_
  have hOne : unitaryAtPlacesVal (1 : UnitaryAtPlaces f (n + 1)) =
      fun _ : Fin f => (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    funext v
    rfl
  rw [hOne, staircaseWeight_one]
  exact one_ne_zero

end RelativeFock

#print axioms RelativeFock.haarAngularLaw_isProbabilityMeasure
#print axioms RelativeFock.staircaseAtPlaces_measurable
#print axioms RelativeFock.staircaseWeight_measurable
#print axioms RelativeFock.staircaseWeight_integrable
#print axioms RelativeFock.staircaseWeight_integral_pos
