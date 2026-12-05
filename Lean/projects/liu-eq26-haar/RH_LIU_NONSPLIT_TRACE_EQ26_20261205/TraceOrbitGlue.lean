import MarkedNonsplitAssembly
import NonsplitLocalOrbit
import Eq26TopOrbitAssembly

/-! Connect the ambient chart gauge to the right-invariant orbit measure.
An ambient basis change preserves the shell mass and intertwines the scalar
normalization, so the chart equality identifies the actual orbit measure. -/

open Function Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Liu.NonsplitTrace

variable {F A B K : Type*} [MeasurableSpace F] [MeasurableSpace A] [MeasurableSpace B]

/-- Compare the two measures using the same fixed-field normalization shell.
The checked chart gauge can be read directly from the invariant orbit measure. -/
theorem orbitGauge_matchesTraceGauge
    (ν : Measure F) (incl : F → B) (hincl : Measurable incl)
    (e : B ≃ᵐ A) (μB : Measure B) (μA γ : Measure A)
    (he : MeasurePreserving e μB μA)
    (QB : B → K) (QA : A → K) (I : Set K) (hI : MeasurableSet (QA ⁻¹' I))
    (hQ : ∀ x, QA (e x) = QB x)
    (NB : B → B) (NA : A → A) (hNB : Measurable NB) (hNA : Measurable NA)
    (hN : ∀ x, e (NB x) = NA (e x)) (d : ℝ≥0∞)
    (horbit : Measure.map incl ν = d • Measure.map NB (μB.restrict (QB ⁻¹' I)))
    (htrace : γ = d • Measure.map NA (μA.restrict (QA ⁻¹' I))) :
    Measure.map (e ∘ incl) ν = γ := by
  have hpre : e ⁻¹' (QA ⁻¹' I) = QB ⁻¹' I := by
    ext x
    change QA (e x) ∈ I ↔ QB x ∈ I
    rw [hQ]
  have hp := he.restrict_preimage hI
  rw [hpre] at hp
  rw [← Measure.map_map e.measurable hincl, horbit, htrace,
    Measure.map_smul _ e.measurable.aemeasurable, Measure.map_map e.measurable hNB]
  have hh : e ∘ NB = NA ∘ e := funext hN
  rw [hh, ← Measure.map_map hNA e.measurable, hp.map_eq]

#print axioms orbitGauge_matchesTraceGauge

end Liu.NonsplitTrace

namespace Liu.Eq26TopOrbit

open Liu.FloorHaar Matrix

variable {I T : Type*} {F : T → Type*}
  [Fintype I] [DecidableEq I] [∀ t, CommRing (F t)] [∀ t, TopologicalSpace (F t)]
  [∀ t, MeasurableSpace (F t)] [∀ t, MeasurableSpace (Matrix I I (F t))ˣ]
  [Fintype T]
  (S : ∀ t, Subgroup (Matrix I I (F t))ˣ) [∀ t, MeasurableMul₂ (S t)]
  (P : ∀ t, Set (I → F t)) (z : I → ∀ t, F t) (H : ∀ t, Subgroup (S t))
  (L : ∀ t, OrbitSection (H t) (P t))
  (hL : ∀ t (g : S t), ((L t).orbit g).val =
    (↑(g : (Matrix I I (F t))ˣ)⁻¹ : Matrix I I (F t)) *ᵥ (fun i => z i t))

/-- Assemble the actual top quotient from checked split or nonsplit witnesses.
The specification on each witness keeps the chosen gauge tied to the chart
used to prove it, and one common product supplies both invariance and conullity. -/
theorem topGauge_from_local_witnesses (good : ∀ t, Set (P t))
    (chartLaw : ∀ t, Measure (P t) → Prop)
    (hlocal : ∀ t, ∃ μ : Measure (P t),
      SigmaFinite μ ∧ chartLaw t μ ∧ μ (good t)ᶜ = 0 ∧
      ∀ g : S t, MeasurePreserving (orbitRight (L t) g) μ μ) :
    ∃ μ : ∀ t, Measure (P t), (∀ t, chartLaw t (μ t)) ∧
      let ν := semilocalOrbitMeasure μ (fibreCoordinates P)
      SigmaFinite ν ∧
        ν ((fibreCoordinates P) ⁻¹' Set.univ.pi good)ᶜ = 0 ∧
        ∀ g, MeasurePreserving (orbitRight (topOrbitSection S P z H L hL) g) ν ν := by
  classical
  choose μ hσ hchart hnull hμ using hlocal
  let _ : ∀ t, SigmaFinite (μ t) := hσ
  let ν := semilocalOrbitMeasure μ (fibreCoordinates P)
  let _ : SigmaFinite ν := (fibreCoordinates P).symm.sigmaFinite_map
  exact ⟨μ, hchart, inferInstance, topGauge_chart_conull P μ good hnull,
    topGauge_right_preserving S P z H L hL μ hμ⟩

#print axioms topGauge_from_local_witnesses

end Liu.Eq26TopOrbit
