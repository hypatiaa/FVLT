import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped ENNReal

namespace HookRH.Archimedean

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Haar measure normalized on the entire compact group. -/
noncomputable def haarProb : Measure G :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

instance : (haarProb G).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

instance : IsProbabilityMeasure (haarProb G) where
  measure_univ := by
    simpa only [haarProb, TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G)))

/-- Left translation of the group coordinate forces independence of the second
coordinate. The second coordinate can have any measurable space. -/
theorem eq_haarProb_prod_map_snd_of_leftInvariant
    {S : Type*} [MeasurableSpace S] (μ : Measure (G × S)) [IsFiniteMeasure μ]
    (hleft : ∀ h : G, μ.map (fun p => (h * p.1, p.2)) = μ) :
    μ = (haarProb G).prod (μ.map Prod.snd) := by
  have : IsFiniteMeasure (μ.map Prod.snd) := μ.isFiniteMeasure_map _
  symm
  apply Measure.prod_eq
  intro A B hA hB
  let ν := (μ.restrict (Prod.snd ⁻¹' B)).map Prod.fst
  have : IsFiniteMeasure ν := (μ.restrict (Prod.snd ⁻¹' B)).isFiniteMeasure_map _
  have hν (C : Set G) (hC : MeasurableSet C) : ν C = μ (C ×ˢ B) := by
    rw [Measure.map_apply measurable_fst hC, Measure.restrict_apply (measurable_fst hC)]
    rfl
  have : ν.IsMulLeftInvariant := by
    rw [← forall_measure_preimage_mul_iff]
    intro h C hC
    have hmul : Measurable (fun g : G => h * g) := measurable_const_mul h
    rw [hν _ (hmul hC), hν C hC]
    have hrect := congrArg (fun ρ : Measure (G × S) => ρ (C ×ˢ B)) (hleft h)
    have hmeas : Measurable (fun p : G × S => (h * p.1, p.2)) :=
      (hmul.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_apply hmeas (hC.prod hB)] at hrect
    exact hrect
  have hslice := Measure.isMulInvariant_eq_smul_of_compactSpace ν (haarProb G)
  have hmass : ν univ = (μ.map Prod.snd) B := by
    rw [hν _ MeasurableSet.univ, Measure.map_apply measurable_snd hB]
    congr 1
    ext p
    simp
  have hscalar : (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) = (μ.map Prod.snd) B := by
    have huniv := congrArg (fun ρ : Measure G => ρ univ) hslice
    rw [Measure.smul_apply, measure_univ (μ := haarProb G)] at huniv
    change ν univ = (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) * 1 at huniv
    rw [mul_one, hmass] at huniv
    exact huniv.symm
  rw [← hν A hA, hslice, Measure.smul_apply]
  change (Measure.haarScalarFactor ν (haarProb G) : ℝ≥0∞) * haarProb G A = _
  rw [hscalar, mul_comm]

end HookRH.Archimedean
