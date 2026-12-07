import ResidualGaussianThree
import GaussianPiRotation

/-! Finite Gaussian columns and the all-rank residual product law. -/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Matrix

noncomputable section

namespace RelativeFock.QRAll

abbrev Vec (n : ℕ) := Fin n → ℂ
abbrev Input (n : ℕ) := Fin n → Vec n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Unitary (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ

local instance : IsProbabilityMeasure complexGaussian := complexGaussian_probability

def columnLaw (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ : Fin n ↦ complexGaussian

instance (n : ℕ) : IsProbabilityMeasure (columnLaw n) := by unfold columnLaw; infer_instance

/-- Input is indexed by columns, so the first index denotes the column number. -/
def ginibre (n : ℕ) : Measure (Input n) :=
  Measure.pi fun _ : Fin n ↦ columnLaw n

instance (n : ℕ) : IsProbabilityMeasure (ginibre n) := by unfold ginibre; infer_instance

def columnMatrix {n : ℕ} (X : Input n) : Mat n := Matrix.of fun i j ↦ X j i

def nextColumns {n : ℕ} (X : Input (n + 1)) : Fin n → Vec (n + 1) :=
  fun j ↦ X j.succ

def rotateTail {n : ℕ} (U : Unitary (n + 1)) (X : Fin n → Vec (n + 1)) : Input n :=
  fun j i ↦ (Matrix.mulVec (star U).val (X j)) i.succ

def residual {n : ℕ} (F : Vec (n + 1) → Unitary (n + 1)) (X : Input (n + 1)) : Input n :=
  rotateTail (F (X 0)) (nextColumns X)

theorem columnHeadTail_preserving (n : ℕ) :
    MeasurePreserving (fun v : Vec (n + 1) ↦ (v 0, fun i : Fin n ↦ v i.succ))
      (columnLaw (n + 1)) (complexGaussian.prod (columnLaw n)) := by
  have heq : (fun v : Vec (n + 1) ↦ (v 0, fun i : Fin n ↦ v i.succ)) =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℂ) 0 := by
    funext v
    change (v 0, fun i : Fin n ↦ v i.succ) = (v 0, fun i : Fin n ↦ v ((0 : Fin (n + 1)).succAbove i))
    simp only [Fin.zero_succAbove]
  rw [heq]
  exact measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ complexGaussian) 0

theorem ginibreHeadTail_preserving (n : ℕ) :
    MeasurePreserving (fun X : Input (n + 1) ↦ (X 0, nextColumns X))
      (ginibre (n + 1))
      ((columnLaw (n + 1)).prod (Measure.pi fun _ : Fin n ↦ columnLaw (n + 1))) := by
  let e : Input (n + 1) ≃ᵐ Vec (n + 1) × (Fin n → Vec (n + 1)) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Vec (n + 1)) 0
  have hEq : (fun X : Input (n + 1) ↦ (X 0, nextColumns X)) = e := by
    funext X
    change (X 0, fun i : Fin n ↦ X i.succ) = (X 0, fun i : Fin n ↦ X ((0 : Fin (n + 1)).succAbove i))
    simp only [Fin.zero_succAbove]
  let (i : Fin (n + 1)) : SigmaFinite (columnLaw (n + 1)) := inferInstance
  rw [hEq]
  exact measurePreserving_piFinSuccAbove
    (α := fun _ : Fin (n + 1) ↦ Vec (n + 1)) (fun _ ↦ columnLaw (n + 1)) 0

/-- Fixing the angular frame, rotate each independent Gaussian column and forget
its head coordinate. The result is exactly the lower-rank Ginibre input. -/
theorem rotateTail_preserving {n : ℕ} (U : Unitary (n + 1)) :
    MeasurePreserving (rotateTail U)
      (Measure.pi fun _ : Fin n ↦ columnLaw (n + 1)) (ginibre n) := by
  have hU : MeasurePreserving (Matrix.mulVec (star U).val) (columnLaw (n + 1))
      (columnLaw (n + 1)) := gaussianPi_unitary_preserving (star U)
  have hdrop : MeasurePreserving (fun v : Vec (n + 1) ↦ fun i : Fin n ↦ v i.succ)
      (columnLaw (n + 1)) (columnLaw n) :=
    measurePreserving_snd.comp (columnHeadTail_preserving n)
  exact measurePreserving_pi _ _ (fun _ : Fin n ↦ hdrop.comp hU)

private theorem rotateFromFirst_measurable {n : ℕ}
    {F : Vec (n + 1) → Unitary (n + 1)} (hF : Measurable F) :
    Measurable (fun p : Vec (n + 1) × (Fin n → Vec (n + 1)) ↦ rotateTail (F p.1) p.2) := by
  let P := Vec (n + 1) × (Fin n → Vec (n + 1))
  have hp₁ : Measurable (Prod.fst : P → Vec (n + 1)) := measurable_fst
  have hp₂ : Measurable (Prod.snd : P → (Fin n → Vec (n + 1))) := measurable_snd
  have hMat : Measurable (fun p : P ↦ (F p.1).val) :=
    measurable_subtype_coe.comp (hF.comp hp₁)
  refine Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_
  change Measurable (fun p : P ↦ ∑ k, star ((F p.1).val k i.succ) * p.2 j k)
  refine Finset.measurable_sum _ fun k _ ↦ ?_
  have hrow : Measurable (fun p : P ↦ (F p.1).val k) :=
    (measurable_pi_apply k).comp hMat
  have hent : Measurable (fun p : P ↦ (F p.1).val k i.succ) :=
    (measurable_pi_apply i.succ).comp hrow
  have hcol : Measurable (fun p : P ↦ p.2 j) := (measurable_pi_apply j).comp hp₂
  exact (Complex.continuous_conj.measurable.comp hent).mul ((measurable_pi_apply k).comp hcol)

set_option maxHeartbeats 1000000 in
/-- The original first column is independent of the residual input in every
rank, for any measurable choice of unitary frame as a function of that column. -/
theorem first_residual_product {n : ℕ} {F : Vec (n + 1) → Unitary (n + 1)} (hF : Measurable F) :
    MeasurePreserving (fun X ↦ (X 0, residual F X)) (ginibre (n + 1))
      ((columnLaw (n + 1)).prod (ginibre n)) := by
  let f : Vec (n + 1) × (Fin n → Vec (n + 1)) → Input n := fun p ↦ rotateTail (F p.1) p.2
  have hm : Measurable f := rotateFromFirst_measurable hF
  have hMap : MeasurePreserving (fun p ↦ (p.1, f p))
      ((columnLaw (n + 1)).prod (Measure.pi fun _ : Fin n ↦ columnLaw (n + 1)))
      ((columnLaw (n + 1)).prod (ginibre n)) :=
    ⟨measurable_fst.prodMk hm, QR3.map_keep_first_of_fixed_law _ _ _ f hm
      (fun x ↦ (rotateTail_preserving (F x)).map_eq)⟩
  exact hMap.comp (ginibreHeadTail_preserving n)

theorem residual_preserving {n : ℕ} {F : Vec (n + 1) → Unitary (n + 1)} (hF : Measurable F) :
    MeasurePreserving (residual F) (ginibre (n + 1)) (ginibre n) :=
  measurePreserving_snd.comp (first_residual_product hF)

theorem residual_measurable {n : ℕ} {F : Vec (n + 1) → Unitary (n + 1)} (hF : Measurable F) :
    Measurable (residual F) :=
  (residual_preserving hF).measurable

end RelativeFock.QRAll

#print axioms RelativeFock.QRAll.rotateTail_preserving
#print axioms RelativeFock.QRAll.first_residual_product
