import CompletionTopInstance
import CompactPlaceIntegers

/-! The compact integer normalization in the actual completion floor is
supplied by the number-field completions themselves. -/

open Matrix MeasureTheory Topology NumberField Set
open Liu.TopPlaces Liu.FloorHaar Liu.FixedCompletion
open scoped Matrix

namespace Liu.Eq26TopFloor

noncomputable section

variable {E I : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype I] [DecidableEq I]

variable (places : Finset (FinitePlace E))
  (stable : ∀ w ∈ places, conjugatePlace w ∈ places)

variable [∀ t, StarRing (orbitCompletion places stable t)]
  [∀ t, ContinuousStar (orbitCompletion places stable t)]
  [∀ t, MeasurableSpace (orbitCompletion places stable t)]
  [∀ t, MeasurableSpace (Matrix I I (orbitCompletion places stable t))ˣ]

/-- The original right Haar is matched against the actual compact integer
stabilizer. Only the chart witnesses enter the local measure hypothesis. -/
abbrev compactCompletionUnitPivotTopFloor
    (J : ∀ t, Matrix I I (orbitCompletion places stable t))
    (N : ℕ) (z : I → ∀ t, orbitCompletion places stable t) (j : I)
    (L : ∀ t, OrbitSection (topStabilizers J z t) (topFibres J N t))
    (hL : ∀ t (g : topGroups J t), ((L t).orbit g).val =
      (↑g.val⁻¹ : Matrix I I (orbitCompletion places stable t)) *ᵥ (fun i => z i t))
    [∀ t, MeasurableMul₂ (topGroups J t)] [∀ t, MeasurableInv (topGroups J t)]
    [SecondCountableTopology (↥(semilocalStabilizer J z))]
    [BorelSpace (↥(semilocalStabilizer J z))]
    [MeasurableMul (↥(semilocalStabilizer J z))] [MeasurableInv (↥(semilocalStabilizer J z))]
    (θ : Measure (semilocalStabilizer J z)) [SigmaFinite θ] [θ.IsMulRightInvariant]
    (hθ : θ (completionIntegralStabilizer places stable J N z L hL
      (fun _ w => isCompact_placeIntegers w.val.val)) = 1)
    (chartLaw : ∀ t, Measure (topFibres J N t) → Prop)
    (hlocal : ∀ t, MeasurableSet (topPivotGood (J t) N j) ∧
      ∃ μ : Measure (topFibres J N t), SigmaFinite μ ∧ chartLaw t μ ∧
        μ (topPivotGood (J t) N j)ᶜ = 0 ∧
        ∀ g : topGroups J t, MeasurePreserving (orbitRight (L t) g) μ μ) :=
  completionUnitPivotTopFloor places stable J N z j L hL
    (fun _ w => isCompact_placeIntegers w.val.val) θ hθ chartLaw hlocal

end

#print axioms compactCompletionUnitPivotTopFloor

end Liu.Eq26TopFloor
