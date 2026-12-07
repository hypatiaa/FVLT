import RecursiveResidual
import RelativeFockBridge

/-! Restriction to the leading block preserves the independent complex Gaussian
law on the retained entries. This handles different ambient sizes at each place. -/

open MeasureTheory MeasureTheory.Measure

noncomputable section

namespace RelativeFock

private theorem coordinate_restriction_preserving {ι ι' E : Type*}
    [Fintype ι] [Fintype ι'] [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {e : ι' → ι} (he : Function.Injective e) :
    MeasurePreserving (fun x : ι → E ↦ fun i : ι' ↦ x (e i))
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : ι' ↦ μ) := by
  classical
  let p : ι → Prop := fun j ↦ j ∈ Set.range e
  let r := Subtype p
  let : Fintype r := Subtype.fintype p
  let e' : ι' ≃ r := Equiv.ofInjective e he
  let (j : r) : SigmaFinite (μ : Measure E) := inferInstance
  let (j : ι') : SigmaFinite (μ : Measure E) := inferInstance
  let ρ : (ι' → E) ≃ᵐ (r → E) := MeasurableEquiv.piCongrLeft (fun _ : r ↦ E) e'
  have hρ : MeasurePreserving ρ (Measure.pi fun _ : ι' ↦ μ) (Measure.pi fun _ : r ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : r ↦ μ) e'
  have hsplit := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ μ) p
  have hproj : MeasurePreserving (fun x : ι → E ↦ fun j : r ↦ x j.val)
      (Measure.pi fun _ : ι ↦ μ) (Measure.pi fun _ : r ↦ μ) :=
    measurePreserving_fst.comp hsplit
  have heq : (fun x : ι → E ↦ fun i : ι' ↦ x (e i)) =
      ρ.symm ∘ (fun x : ι → E ↦ fun j : r ↦ x j.val) := rfl
  rw [heq]
  exact (hρ.symm ρ).comp hproj

abbrev AmbientSamples {f : ℕ} (N : Fin f → ℕ) :=
  (v : Fin f) → Fin (N v) → Fin (N v) → ℂ

def ambientGaussian {f : ℕ} (N : Fin f → ℕ) : Measure (AmbientSamples N) :=
  Measure.pi fun v ↦ QRAll.ginibre (N v)

instance {f : ℕ} (N : Fin f → ℕ) : IsProbabilityMeasure (ambientGaussian N) := by
  unfold ambientGaussian
  infer_instance

def leadingSamples {f q : ℕ} {N : Fin f → ℕ} (h : ∀ v, q ≤ N v)
    (Z : AmbientSamples N) : FockConfig f q :=
  fun v i j ↦ Z v (Fin.castLE (h v) i) (Fin.castLE (h v) j)

private theorem leading_one_preserving {N q : ℕ} (h : q ≤ N) :
    MeasurePreserving (fun Z : QRAll.Input N ↦ fun i j : Fin q ↦
      Z (Fin.castLE h i) (Fin.castLE h j)) (QRAll.ginibre N) (QRAll.ginibre q) := by
  let e : Fin q → Fin N := Fin.castLE h
  have hi : Function.Injective e := Fin.castLE_injective h
  have hr : MeasurePreserving (fun Z : QRAll.Input N ↦ fun i : Fin q ↦ Z (e i))
      (QRAll.ginibre N) (Measure.pi fun _ : Fin q ↦ QRAll.columnLaw N) :=
    coordinate_restriction_preserving (QRAll.columnLaw N) hi
  let : IsProbabilityMeasure complexGaussian := complexGaussian_probability
  have hc : MeasurePreserving (fun x : Fin N → ℂ ↦ fun j : Fin q ↦ x (e j))
      (QRAll.columnLaw N) (QRAll.columnLaw q) :=
    coordinate_restriction_preserving complexGaussian hi
  have hcol : MeasurePreserving (fun Z : Fin q → QRAll.Vec N ↦ fun i j : Fin q ↦ Z i (e j))
      (Measure.pi fun _ : Fin q ↦ QRAll.columnLaw N) (QRAll.ginibre q) :=
    measurePreserving_pi _ _ (fun _ : Fin q ↦ hc)
  exact hcol.comp hr

/-- Under the ambient independent Gaussian, the retained leading blocks have
exactly the independent standard Gaussian law at the reduced matrix size. -/
theorem leadingSamples_preserving {f q : ℕ} {N : Fin f → ℕ} (h : ∀ v, q ≤ N v) :
    MeasurePreserving (leadingSamples h) (ambientGaussian N)
      (Measure.pi fun _ : Fin f ↦ QRAll.ginibre q) := by
  exact measurePreserving_pi _ _ (fun v ↦ leading_one_preserving (h v))

end RelativeFock

#print axioms RelativeFock.leadingSamples_preserving
