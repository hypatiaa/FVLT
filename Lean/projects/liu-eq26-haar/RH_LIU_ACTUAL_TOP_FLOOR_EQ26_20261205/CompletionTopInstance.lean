import ChosenCompletionTop
import UnitPivotTopFloor

/-! Feed the original valuation integer rings into the normalization
theorem. This makes the choice of K_T explicit rather than a new parameter. -/

open Matrix MeasureTheory Topology NumberField Set
open Liu.TopPlaces Liu.FloorHaar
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

/-- The assembled theorem on actual completed fields and their own valuation
integer lattices. For the paper's support, use chosenTopPlaceSet and its
CM-stability theorem. The remaining arguments are the geometric local witnesses,
the original terminal right Haar, and the original conull section. -/
abbrev completionTopFloorWithIntegers (J : ∀ t, Matrix I I (orbitCompletion places stable t))
    (N : ℕ) (z : I → ∀ t, orbitCompletion places stable t)
    (L : ∀ t, OrbitSection (topStabilizers J z t) (topFibres J N t))
    (hL : ∀ t (g : topGroups J t), ((L t).orbit g).val =
      (↑g.val⁻¹ : Matrix I I (orbitCompletion places stable t)) *ᵥ (fun i => z i t))
    [∀ t, MeasurableMul₂ (topGroups J t)] [∀ t, MeasurableInv (topGroups J t)]
    [SecondCountableTopology (↥(semilocalStabilizer J z))]
    [BorelSpace (↥(semilocalStabilizer J z))]
    [MeasurableMul (↥(semilocalStabilizer J z))] [MeasurableInv (↥(semilocalStabilizer J z))]
    (hc : ∀ t, ∀ w : PlacesInOrbit places stable t,
      IsCompact ((CompletionIntegers w.val.val).toSubring : Set (CompletionAt w.val.val))) := by
  letI : Fintype (PlaceOrbit places stable) := Fintype.ofFinite _
  exact actualTopFloor_from_localPlaces J N z L hL (orbitIntegerRing places stable)
    (fun t => orbitIntegerRing_isCompact places stable t (hc t))
    (orbitIntegerRing_isOpen places stable)

/-- The actual integer rings give the compact normalization cell in the
regrouped completion coordinates. -/
abbrev completionIntegralStabilizer (J : ∀ t, Matrix I I (orbitCompletion places stable t))
    (N : ℕ) (z : I → ∀ t, orbitCompletion places stable t)
    (L : ∀ t, OrbitSection (topStabilizers J z t) (topFibres J N t))
    (hL : ∀ t (g : topGroups J t), ((L t).orbit g).val =
      (↑g.val⁻¹ : Matrix I I (orbitCompletion places stable t)) *ᵥ (fun i => z i t))
    (hc : ∀ t, ∀ w : PlacesInOrbit places stable t,
      IsCompact ((CompletionIntegers w.val.val).toSubring : Set (CompletionAt w.val.val))) :=
  @actualIntegralStabilizer
    (PlaceOrbit places stable) I (Fintype.ofFinite _) inferInstance inferInstance
    (orbitCompletion places stable) inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    J N z L hL (orbitIntegerRing places stable)
      (fun t => orbitIntegerRing_isCompact places stable t (hc t))
      (orbitIntegerRing_isOpen places stable)

/-- The unit-pivot convolution on the actual completions, with the integer
ring normalization fixed in its type. Each supplied local chart witness keeps
its own chart law in the conclusion. -/
abbrev completionUnitPivotTopFloor (J : ∀ t, Matrix I I (orbitCompletion places stable t))
    (N : ℕ) (z : I → ∀ t, orbitCompletion places stable t) (j : I)
    (L : ∀ t, OrbitSection (topStabilizers J z t) (topFibres J N t))
    (hL : ∀ t (g : topGroups J t), ((L t).orbit g).val =
      (↑g.val⁻¹ : Matrix I I (orbitCompletion places stable t)) *ᵥ (fun i => z i t))
    [∀ t, MeasurableMul₂ (topGroups J t)] [∀ t, MeasurableInv (topGroups J t)]
    [SecondCountableTopology (↥(semilocalStabilizer J z))]
    [BorelSpace (↥(semilocalStabilizer J z))]
    [MeasurableMul (↥(semilocalStabilizer J z))] [MeasurableInv (↥(semilocalStabilizer J z))]
    (hc : ∀ t, ∀ w : PlacesInOrbit places stable t,
      IsCompact ((CompletionIntegers w.val.val).toSubring : Set (CompletionAt w.val.val)))
    (θ : Measure (semilocalStabilizer J z)) [SigmaFinite θ] [θ.IsMulRightInvariant]
    (hθ : θ (completionIntegralStabilizer places stable J N z L hL hc) = 1)
    (chartLaw : ∀ t, Measure (topFibres J N t) → Prop)
    (hlocal : ∀ t, MeasurableSet (topPivotGood (J t) N j) ∧
      ∃ μ : Measure (topFibres J N t), SigmaFinite μ ∧ chartLaw t μ ∧
        μ (topPivotGood (J t) N j)ᶜ = 0 ∧
        ∀ g : topGroups J t, MeasurePreserving (orbitRight (L t) g) μ μ) := by
  letI : Fintype (PlaceOrbit places stable) := Fintype.ofFinite _
  exact actualUnitPivotTopFloor J N z j L hL (orbitIntegerRing places stable)
    (fun t => orbitIntegerRing_isCompact places stable t (hc t))
    (orbitIntegerRing_isOpen places stable) θ hθ chartLaw hlocal

end

#print axioms completionIntegralStabilizer
#print axioms completionTopFloorWithIntegers
#print axioms completionUnitPivotTopFloor

end Liu.Eq26TopFloor
