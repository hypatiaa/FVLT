import ActualTopFloor
import CompletionTopTypes

/-! Specialize the assembled top-floor operator to the actual finite places of
Liu's coefficient field and to their original valuation integer rings. -/

open Matrix MeasureTheory Topology NumberField
open scoped Matrix
open Liu.TopPlaces Liu.FloorHaar

namespace Liu.Eq26TopFloor

noncomputable section

variable {E I : Type*} [Field E] [NumberField E] [IsCMField E]
  [Fintype I] [DecidableEq I]

abbrev chosenTopPlaceSet (M N : ℕ)
    (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) :=
  chosenPlaces M N basis inverseBasis ratios classReps inverseClassReps extra

theorem chosenTopPlaceStable (M N : ℕ)
    (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) :
    ∀ w ∈ chosenTopPlaceSet M N basis inverseBasis ratios classReps inverseClassReps extra,
      conjugatePlace w ∈ chosenTopPlaceSet M N basis inverseBasis ratios classReps inverseClassReps extra :=
  fun w hw => (conjugationClosure_stable _ w).2 hw

/-- The inferred output is the original-floor theorem with every local scalar
entry in the actual completion represented by that place orbit. -/
abbrev chosenCompletionTopAssembly
    (M N : ℕ) (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) :=
  @actualTopFloor_from_localPlaces
    (ChosenOrbit M N basis inverseBasis ratios classReps inverseClassReps extra)
    I (Fintype.ofFinite _) inferInstance inferInstance
    (orbitCompletion
      (chosenTopPlaceSet M N basis inverseBasis ratios classReps inverseClassReps extra)
      (chosenTopPlaceStable M N basis inverseBasis ratios classReps inverseClassReps extra))

end

#print axioms chosenCompletionTopAssembly

end Liu.Eq26TopFloor
