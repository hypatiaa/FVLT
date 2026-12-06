import MarkedPlaceModels
import ActualSkewTraceHaar

/-! Trace-one integers in precisely the original place-orbit rings.
Select them before choosing marked hyperbolic coordinates. -/

open NumberField MeasureTheory Set
open Liu.TopPlaces Liu.FixedCompletion

namespace Liu.Eq26TopFloor

noncomputable section

set_option linter.style.haveILetI false

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)

variable (w : Selected S)

local notation "o" => orbitOf S stable w
local notation "Rₒ" => orbitCompletion S stable o

/-- The split trace-one vector is `(1,0)` in the actual two-place model. -/
theorem actualSplit_traceOneInteger (hw : conjugatePlace w.val ≠ w.val) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    ∃ τ : Rₒ, τ ∈ orbitIntegerRing S stable o ∧ τ + star τ = 1 ∧
      splitCompletionPair S stable w hw τ = (1, 0) := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  let ξ := splitCompletionPair S stable w hw
  let τ := ξ.symm (1, 0)
  have hξ : ξ τ = (1, 0) := ξ.apply_symm_apply _
  refine ⟨τ, ?_, ?_, hξ⟩
  · apply (splitCompletionPair_mem_integers S stable w hw τ).mp
    change (ξ τ).1 ∈ CompletionIntegers w.val ∧ (ξ τ).2 ∈ CompletionIntegers w.val
    rw [hξ]
    exact ⟨(CompletionIntegers w.val).toSubring.one_mem, (CompletionIntegers w.val).toSubring.zero_mem⟩
  · apply ξ.injective
    rw [map_add, map_one]
    have hstar : ξ (star τ) = (ξ τ).swap := splitCompletionPair_star S stable w hw τ
    rw [hstar, hξ]
    simp

variable {d q : ℕ} (hd : d % 18480 = 9239) (hq : 0 < q) (hq₀ : 18480 ∣ q)
  {t ζ : E} (ht : t ^ 2 = -(d : E)) (hζ : IsPrimitiveRoot ζ q)

include hd hq hq₀ ht hζ in
/-- On a fixed place, transfer the integral vector from the actual
mass-one skew-trace theorem back through evaluation on the singleton. -/
theorem actualFixed_traceOneInteger (hw : conjugatePlace w.val = w.val) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    ∃ τ : Rₒ, τ ∈ orbitIntegerRing S stable o ∧ τ + star τ = 1 := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  let K := PlaceField (realPlace w.val)
  let L := PlaceField w.val
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  letI : MeasurableSpace L := borel L
  letI : BorelSpace L := ⟨rfl⟩
  letI := secondCountable_placeField (realPlace w.val)
  letI := secondCountable_placeField w.val
  letI := properSpace_placeField (realPlace w.val)
  letI := properSpace_placeField w.val
  letI := completionAlgebra (K := maximalRealSubfield E) (L := E) (realPlace w.val) w.val
  let μK : Measure K := completionIntegerHaar (realPlace w.val)
  let μL : Measure L := completionIntegerHaar w.val
  obtain ⟨τ₀, hτ₀, _, _, hτi, _, _⟩ :=
    liu_actualFixed_skewTraceHaar w.val hw hd hq hq₀ ht hζ μK μL
      (completionIntegerHaar_self _) (completionIntegerHaar_self _)
  let ξ := fixedCompletionSingle S stable w hw
  let τ := ξ.symm τ₀
  have hξ : ξ τ = τ₀ := ξ.apply_symm_apply _
  refine ⟨τ, (fixedCompletionSingle_mem_integers S stable w hw τ).mp ?_, ?_⟩
  · change ξ τ ∈ CompletionIntegers w.val
    rw [hξ]
    exact hτi
  · apply ξ.injective
    rw [map_add, map_one]
    have hstar : ξ (star τ) = fixedCompletedConj w.val hw (ξ τ) :=
      fixedCompletionSingle_star S stable w hw τ
    rw [hstar, hξ]
    have htr := fixedCompletion_trace w.val hw (realPlace w.val) τ₀
    change algebraMap K L (Algebra.trace K L τ₀) = τ₀ + fixedCompletedConj w.val hw τ₀ at htr
    rw [hτ₀, map_one] at htr
    exact htr.symm

include hd hq hq₀ ht hζ in
theorem actualOrbit_traceOneInteger (p : PlaceOrbit S stable) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) p
    ∃ τ : orbitCompletion S stable p, τ ∈ orbitIntegerRing S stable p ∧ τ + star τ = 1 := by
  refine Quotient.inductionOn p ?_
  intro v
  by_cases hv : conjugatePlace v.val = v.val
  · exact actualFixed_traceOneInteger S stable v hd hq hq₀ ht hζ hv
  · obtain ⟨τ, hi, htr, _⟩ := actualSplit_traceOneInteger S stable v hv
    exact ⟨τ, hi, htr⟩

include hd hq hq₀ ht hζ in
/-- Choose the integral trace-one scalar on every orbit of the actual place set. -/
theorem actualOrbit_traceOneFamily :
    ∃ τ : ∀ p, orbitCompletion S stable p,
      ∀ p, letI := orbitCompletionStarRing (S := S) (stable := stable) p
           τ p ∈ orbitIntegerRing S stable p ∧ τ p + star (τ p) = 1 := by
  exact ⟨fun p => Classical.choose (actualOrbit_traceOneInteger S stable hd hq hq₀ ht hζ p),
    fun p => Classical.choose_spec (actualOrbit_traceOneInteger S stable hd hq hq₀ ht hζ p)⟩

#print axioms actualSplit_traceOneInteger
#print axioms actualFixed_traceOneInteger
#print axioms actualOrbit_traceOneFamily

end

end Liu.Eq26TopFloor
