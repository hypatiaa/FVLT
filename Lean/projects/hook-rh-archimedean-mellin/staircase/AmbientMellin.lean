import LeadingGaussian
import ArchimedeanGammaMoments

/-! The normalized moment on the full matrix samples follows from the leading
block theorem when the polynomial evaluation factors through that block. -/

open MeasureTheory

noncomputable section

namespace RelativeFock

def ambientRelativeMoment {f q : ℕ} {N : Fin f → ℕ}
    (P : AmbientSamples N → ℂ) (logRadius : AmbientSamples N → Fin q → Fin f → ℝ)
    (η : ℕ → Fin f → ℝ) : ℝ :=
  (∫ Z, ‖P Z‖ ^ 2 * relativeInsertion (logRadius Z) η ∂ambientGaussian N) /
    (∫ Z, ‖P Z‖ ^ 2 ∂ambientGaussian N)

def AmbientMellinBridge {f q : ℕ} {N : Fin f → ℕ} (B Δ : ℕ)
    (P : AmbientSamples N → ℂ) (logRadius : AmbientSamples N → Fin q → Fin f → ℝ) : Prop :=
  (0 < ∫ Z, ‖P Z‖ ^ 2 ∂ambientGaussian N) ∧
    ∀ η : ℕ → Fin f → ℝ,
      (∀ u : Fin q, ∀ v : Fin f, 0 < (B : ℝ) + 1 + (Δ : ℝ) * u.val + center (η u.val) v) →
      Integrable (fun Z ↦ ‖P Z‖ ^ 2 * relativeInsertion (logRadius Z) η) (ambientGaussian N) ∧
        ambientRelativeMoment P logRadius η = towerMellin (B : ℝ) (Δ : ℝ) q η

/-- Pull the exact moment and integrability back from the reduced Gaussian
space without changing the normalizing integral. -/
theorem ambientMellin_of_leading {f q : ℕ} {N : Fin f → ℕ} (h : ∀ v, q ≤ N v)
    (B Δ : ℕ) (μ : Measure (FockConfig f q))
    (P : FockConfig f q → ℂ) (Pambient : AmbientSamples N → ℂ)
    (logRadius : FockConfig f q → Fin q → Fin f → ℝ)
    (hμ : MeasurePreserving (leadingSamples h) (ambientGaussian N) μ)
    (hP : Measurable P) (hpoly : ∀ Z, Pambient Z = P (leadingSamples h Z))
    (hBridge : ArchimedeanMellinBridge B Δ μ P logRadius) :
    AmbientMellinBridge B Δ Pambient (logRadius ∘ leadingSamples h) := by
  have hd : Measurable (fun Z ↦ ‖P Z‖ ^ 2) := by fun_prop
  have hDen := integral_map (μ := ambientGaussian N) hμ.measurable.aemeasurable
    hd.aestronglyMeasurable
  rw [hμ.map_eq] at hDen
  simp only [← hpoly] at hDen
  refine ⟨hDen ▸ hBridge.1, fun η hη ↦ ?_⟩
  obtain ⟨hi, hM⟩ := hBridge.2 η hη
  have hiMap : Integrable (fun Z ↦ ‖P Z‖ ^ 2 * relativeInsertion (logRadius Z) η)
      (Measure.map (leadingSamples h) (ambientGaussian N)) := by
    rw [hμ.map_eq]
    exact hi
  have hNum := integral_map (μ := ambientGaussian N) hμ.measurable.aemeasurable
    hiMap.aestronglyMeasurable
  rw [hμ.map_eq] at hNum
  simp only [← hpoly] at hNum
  refine ⟨?_, ?_⟩
  · have hi' := hiMap.comp_measurable hμ.measurable
    change Integrable (fun Z ↦ ‖P (leadingSamples h Z)‖ ^ 2 *
      relativeInsertion (logRadius (leadingSamples h Z)) η) (ambientGaussian N) at hi'
    simpa only [Function.comp_apply, ← hpoly] using hi'
  · unfold ambientRelativeMoment
    change ((∫ Z, ‖Pambient Z‖ ^ 2 * relativeInsertion (logRadius (leadingSamples h Z)) η
        ∂ambientGaussian N) / (∫ Z, ‖Pambient Z‖ ^ 2 ∂ambientGaussian N)) = _
    rw [← hNum, ← hDen]
    exact hM

/-- At a terminal stage with no active minor, the normalized moment is one. -/
theorem archimedeanMellinBridge_empty {f : ℕ} (B Δ : ℕ)
    (μ : Measure (FockConfig f 0)) [IsProbabilityMeasure μ]
    (logRadius : FockConfig f 0 → Fin 0 → Fin f → ℝ) :
    ArchimedeanMellinBridge B Δ μ (fun _ ↦ 1) logRadius := by
  constructor
  · simp
  · intro η _
    simp [relativeInsertion, fockRelativeMoment, towerMellin]

end RelativeFock

#print axioms RelativeFock.ambientMellin_of_leading
#print axioms RelativeFock.archimedeanMellinBridge_empty
