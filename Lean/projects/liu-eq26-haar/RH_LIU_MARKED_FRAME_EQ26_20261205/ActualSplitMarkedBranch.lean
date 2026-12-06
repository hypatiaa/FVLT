import MarkedGaugeBranches
import MarkedPlaceModels

/-! No chosen copy of a split algebra enters the marked gauge. Both
factors are the actual completions in the selected conjugation orbit. -/

open Function NumberField Set MeasureTheory MeasureTheory.Measure Matrix
open Liu.TopPlaces Liu.FixedCompletion Liu.FloorHaar
open Liu.SplitTopPlace Liu.SplitPivotNull
open scoped Matrix Valued

namespace Liu.Eq26TopFloor

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

noncomputable section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)
  (w : Selected S) (hw : conjugatePlace w.val ≠ w.val)

local notation "Rₒ" => orbitCompletion S stable (orbitOf S stable w)
local notation "Kᵥ" => CompletionAt w.val
local notation "Ξ" => splitCompletionPair S stable w hw
local notation "o" => orbitOf S stable w

local instance (v : FinitePlace E) : LocallyCompactSpace (CompletionAt v) := by
  letI := properSpace_placeField v
  infer_instance

include hw in
/-- On the original two-place orbit the checked chart law uses the Haar
measure of the actual integer ring at the first place. -/
theorem liu_actualSplit_markedLocal
    [MeasurableSpace Rₒ] [BorelSpace Rₒ]
    [MeasurableSpace Kᵥ] [BorelSpace Kᵥ]
    [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) Rₒ)ˣ]
    [BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) Rₒ)ˣ]
    (B : (Matrix (Fin n) (Fin n) Rₒ)ˣ)
    (hB : letI := orbitCompletionStarRing (S := S) (stable := stable) o; B.valᴴ = B.val)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → Rₒ)
    (hz : letI := orbitCompletionStarRing (S := S) (stable := stable) o; z ∈ topNormFibre (markedFrameGram B.val) N) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    letI := secondCountable_placeField w.val
    let G := LiuGluedFactors.markedFrameGramUnit B
    let p := topPivotGood G.val N (Fin.succ 0)
    let ξ := Ξ
    let e := actualSplitNormCoordinates ξ
      (splitCompletionPair_continuous S stable w hw).measurable
      (splitCompletionPair_inverse_continuous S stable w hw).measurable
      (splitCompletionPair_star S stable w hw) G (markedFrameGram_hermitian B.val hB) N
    ∃ O : OrbitSection (topMarkedStabilizer G.val z) (topNormFibre G.val N),
      (∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) Rₒ) *ᵥ z) ∧
      MeasurableSet p ∧ ∃ μ : Measure (topNormFibre G.val N), SigmaFinite μ ∧
        Measure.map (Subtype.val ∘ e) μ = gaugeY (completionIntegerHaar w.val) (Fin.succ 0) (-(N : Kᵥ)) ∧
        μ pᶜ = 0 ∧ ∀ g, MeasurePreserving (orbitRight O g) μ μ := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  letI := orbitCompletionContinuousStar (S := S) (stable := stable) o
  letI := orbitCompletion_secondCountable (S := S) (stable := stable) o
  letI := orbitCompletion_isOpenUnits (S := S) (stable := stable) o
  letI := secondCountable_placeField w.val
  letI := properSpace_placeField w.val
  letI : CharZero Kᵥ := charZero_of_injective_ringHom
    (FinitePlace.embedding w.val.maximalIdeal).injective
  have hu : IsUnit (-(N : Rₒ)) := by
    have hh : IsUnit (Ξ (-(N : Rₒ))) := by
      rw [map_neg, map_natCast, Prod.isUnit_iff]
      exact ⟨(neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)).isUnit,
        (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)).isUnit⟩
    simpa using hh.map (Ξ).symm.toMonoidHom
  exact split_markedFrame_local Ξ (splitCompletionPair_continuous S stable w hw).measurable
    (splitCompletionPair_inverse_continuous S stable w hw).measurable
    (splitCompletionPair_star S stable w hw) (completionIntegerHaar w.val) B hB N hN hu z hz

#print axioms liu_actualSplit_markedLocal

end

end Liu.Eq26TopFloor
