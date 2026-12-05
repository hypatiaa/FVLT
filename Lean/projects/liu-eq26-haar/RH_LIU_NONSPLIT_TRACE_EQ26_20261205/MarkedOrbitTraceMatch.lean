import TraceOrbitGlue

/-! Use the same original half-pair basis on the local unitary orbit and the
marked trace chart. Coordinate deletion is an actual product Haar equivalence. -/

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

variable {L : Type*} [MeasurableSpace L]

/-- Put the live hyperbolic pivot first and its mate last, keeping the other
basis coordinates in their original order. -/
def markedAmbientCoordinates {n : ℕ} (mate : Fin (n+2)) (pivot : Fin (n+1)) :
    (Fin (n+2) → L) ≃ᵐ (L × (Fin n → L)) × L :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => L) mate).trans <|
    ((MeasurableEquiv.refl L).prodCongr
      (MeasurableEquiv.piFinSuccAbove (fun _ => L) pivot)).trans MeasurableEquiv.prodComm

/-- The reindexing preserves the three original mass-one-coordinate Haar factors. -/
theorem markedAmbientCoordinates_preserving {n : ℕ} (μ : Measure L) [SigmaFinite μ]
    (mate : Fin (n+2)) (pivot : Fin (n+1)) :
    MeasurePreserving (markedAmbientCoordinates mate pivot)
      (Measure.pi fun _ : Fin (n+2) => μ)
      ((μ.prod (Measure.pi fun _ : Fin n => μ)).prod μ) := by
  have h₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (n+2) => μ) mate
  have h₂ := (MeasurePreserving.id μ).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) pivot)
  have h₃ := Measure.measurePreserving_swap (μ := μ)
    (ν := μ.prod (Measure.pi fun _ : Fin n => μ))
  exact h₃.comp (h₂.comp h₁)

variable {K : Type*} [Field K] [NontriviallyNormedField L] [Algebra K L]

/-- The invariant norm-fibre measure and the trace gauge agree in the actual
marked coordinate order. Both input identities use the same shell and scalar. -/
theorem map_fibreOrbitGauge_eq_markedTraceGauge {n : ℕ}
    (μ : Measure L) [SigmaFinite μ] (mate : Fin (n+2)) (pivot : Fin (n+1))
    (Q : ((L × (Fin n → L)) × L) → K) (c : K → K) (I : Set K)
    (hI : MeasurableSet (Q ⁻¹' I)) (β : K) (d : ℝ≥0∞)
    (ν : Measure (Liu.NonsplitUnitary.HermitianFibre (Q ∘ markedAmbientCoordinates mate pivot) β))
    (γ : Measure ((L × (Fin n → L)) × L))
    (hNB : Measurable (Liu.NonsplitUnitary.normalizeHermitian
      (Q ∘ markedAmbientCoordinates mate pivot) c))
    (hNA : Measurable fun x => scaleMarked (algebraMap K L (c (Q x))) x)
    (hν : Measure.map Subtype.val ν = d •
      Measure.map (Liu.NonsplitUnitary.normalizeHermitian
        (Q ∘ markedAmbientCoordinates mate pivot) c)
        ((Measure.pi fun _ : Fin (n+2) => μ).restrict
          ((Q ∘ markedAmbientCoordinates mate pivot) ⁻¹' I)))
    (hγ : γ = d • Measure.map (fun x => scaleMarked (algebraMap K L (c (Q x))) x)
      (((μ.prod (Measure.pi fun _ : Fin n => μ)).prod μ).restrict (Q ⁻¹' I))) :
    Measure.map (markedAmbientCoordinates mate pivot ∘ Subtype.val) ν = γ :=
  orbitGauge_matchesTraceGauge ν Subtype.val measurable_subtype_coe
    (markedAmbientCoordinates mate pivot) _ _ γ
    (markedAmbientCoordinates_preserving μ mate pivot) _ Q I hI
    (fun _ => rfl) _ _ hNB hNA (fun _ => rfl) d hν hγ

#print axioms markedAmbientCoordinates_preserving
#print axioms map_fibreOrbitGauge_eq_markedTraceGauge

end Liu.NonsplitTrace
