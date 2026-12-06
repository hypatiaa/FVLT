import MarkedGaugeBranches
import MarkedPlaceModels
import ActualSkewTraceHaar

/-! On an actual fixed completion Liu's trace, norm, skew measure and
pivot law are supplied by the arithmetic completion theorems. -/

open NumberField IsDedekindDomain Set MeasureTheory MeasureTheory.Measure Matrix
open Liu.TopPlaces Liu.FixedCompletion Liu.FloorHaar Liu.NonsplitTrace
open scoped WithZero Valued NNReal Matrix

namespace Liu.Eq26TopFloor

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

noncomputable section

private def gaugeScale : ℤᵐ⁰ →*₀ ℝ≥0 := WithZeroMulInt.toNNReal (e := 2) (by norm_num)

private theorem gaugeScale_strictMono : StrictMono gaugeScale :=
  WithZeroMulInt.toNNReal_strictMono (e := 2) (by norm_num)

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  (w : FinitePlace E) (hw : conjugatePlace w = w)

local notation "E₀" => maximalRealSubfield E
local notation "Kᵥ" => PlaceField (realPlace w)
local notation "L𝓌" => PlaceField w
local notation "baseAlg" => completionAlgebra (K := E₀) (L := E) (realPlace w) w
local notation "nK" => sharedNormedField Kᵥ gaugeScale gaugeScale_strictMono
local notation "nL" => sharedNormedField L𝓌 gaugeScale gaugeScale_strictMono

omit [IsCMField E] in
private theorem gaugeAlgebraVal (he : w.maximalIdeal.asIdeal.ramificationIdx (𝓞 E₀) = 1) :
    letI := baseAlg
    ∀ x : Kᵥ, (Valued.v (algebraMap Kᵥ L𝓌 x) : ℤᵐ⁰) = Valued.v x :=
  completionInclusion_unramified_value (realPlace w) w he

variable {n d q : ℕ} (hd : d % 18480 = 9239) (hq : 0 < q) (hq₀ : 18480 ∣ q)
  {b ζ : E} (hb : b ^ 2 = -(d : E)) (hζ : IsPrimitiveRoot ζ q)

set_option maxHeartbeats 1000000 in
include hw hd hq hq₀ hb hζ in
/-- No free trace measure, modulus identity, local isometry, or invariant
measure enters the actual fixed-place marked witness. -/
theorem liu_actualFixed_markedLocal
    [MeasurableSpace Kᵥ] [BorelSpace Kᵥ] [MeasurableSpace L𝓌] [BorelSpace L𝓌]
    [MeasurableSpace (Matrix (Fin (n+2)) (Fin (n+2)) L𝓌)ˣ]
    [BorelSpace (Matrix (Fin (n+2)) (Fin (n+2)) L𝓌)ˣ]
    (B : (Matrix (Fin n) (Fin n) L𝓌)ˣ)
    (hB : letI := fixedCompletionStarRing w hw; B.valᴴ = B.val)
    (N : ℕ) (hN : N ≠ 0) (z : Fin (n+2) → L𝓌)
    (hz : letI := fixedCompletionStarRing w hw; z ∈ topNormFibre (markedFrameGram B.val) N) :
    letI := fixedCompletionStarRing w hw
    letI := baseAlg
    let G := markedFrameGram B.val
    let p := topPivotGood G N (Fin.succ 0)
    ∃ O : OrbitSection (topMarkedStabilizer G z) (topNormFibre G N),
      (∀ g, (O.orbit g).val = (↑g.val⁻¹ : Matrix (Fin (n+2)) (Fin (n+2)) L𝓌) *ᵥ z) ∧
      MeasurableSet p ∧ ∃ ν : Measure (topNormFibre G N), SigmaFinite ν ∧
        (∃ (τ : L𝓌) (μβ : Measure (Algebra.trace Kᵥ L𝓌).toAddMonoidHom.ker),
          SFinite μβ ∧ τ ∈ PlaceIntegers w ∧
          μβ {y | (y : L𝓌) ∈ PlaceIntegers w} = 1 ∧
          ∃ hτ : Algebra.trace Kᵥ L𝓌 τ = 1,
          MeasurePreserving (traceSplit (Algebra.trace Kᵥ L𝓌).toAddMonoidHom
            (scalarTraceSection τ) (scalarTraceSection_rightInverse (Algebra.trace Kᵥ L𝓌) τ hτ))
            (completionIntegerHaar w) ((completionIntegerHaar (realPlace w)).prod μβ) ∧
          Measure.map (markedAmbientCoordinates 0 0 ∘ Subtype.val) ν =
            markedTraceDensity B.val τ (completionIntegerHaar w) μβ (-(N : Kᵥ))) ∧
        ν pᶜ = 0 ∧ ∀ g, MeasurePreserving (orbitRight O g) ν ν := by
  letI := fixedCompletionStarRing w hw
  letI := fixedCompletionContinuousStar w hw
  letI := baseAlg
  letI := secondCountable_placeField (realPlace w)
  letI := secondCountable_placeField w
  letI := properSpace_placeField (realPlace w)
  letI := properSpace_placeField w
  letI : LocallyCompactSpace Kᵥ := inferInstance
  letI : LocallyCompactSpace L𝓌 := inferInstance
  let μK := completionIntegerHaar (realPlace w)
  let μL := completionIntegerHaar w
  have hKmass : μK (PlaceIntegers (realPlace w) : Set Kᵥ) = 1 := completionIntegerHaar_self _
  have hLmass : μL (PlaceIntegers w : Set L𝓌) = 1 := completionIntegerHaar_self _
  obtain ⟨τ,hτ,μβ,hσ,hτi,hβ,htrace⟩ :=
    liu_actualFixed_skewTraceHaar w hw hd hq hq₀ hb hζ μK μL hKmass hLmass
  have hmod := liu_actualFixed_pivotModulus w hw hd hq hq₀ hb hζ μK μL hKmass hLmass
  have he := liu_finitePlace_ramificationIdx_eq_one hd hq hq₀ hb hζ w
  letI : NontriviallyNormedField Kᵥ := nK
  letI : NontriviallyNormedField L𝓌 := nL
  letI : NormedField Kᵥ := (nK).toNormedField
  letI : NormedField L𝓌 := (nL).toNormedField
  letI : CharZero Kᵥ := charZero_of_injective_ringHom
    (FinitePlace.embedding (realPlace w).maximalIdeal).injective
  letI : CharZero L𝓌 := charZero_of_injective_ringHom
    (FinitePlace.embedding w.maximalIdeal).injective
  letI : NormedAlgebra Kᵥ L𝓌 := sharedNormedAlgebra gaugeScale gaugeScale_strictMono (gaugeAlgebraVal w he)
  letI : IsUltrametricDist Kᵥ := sharedNorm_isUltrametric Kᵥ gaugeScale gaugeScale_strictMono
  letI : IsUltrametricDist L𝓌 := sharedNorm_isUltrametric L𝓌 gaugeScale gaugeScale_strictMono
  letI := rankOneOfSharedEmbedding (F := L𝓌) gaugeScale gaugeScale_strictMono
  letI : ProperSpace L𝓌 := (Valued.integer.properSpace_iff_compactSpace_integer
    (K := L𝓌) (Γ₀ := ℤᵐ⁰)).2 (isCompact_iff_compactSpace.mp (isCompact_placeIntegers w))
  letI : SFinite μβ := hσ
  have hdeg := fixedCompletion_finrank w hw (realPlace w)
  letI : Algebra.IsQuadraticExtension Kᵥ L𝓌 := ⟨hdeg⟩
  letI : IsGalois Kᵥ L𝓌 := Algebra.IsQuadraticExtension.isGalois Kᵥ L𝓌
  let c := fixedCompletedAlgConj w hw (realPlace w)
  have hc : c ≠ 1 := fun h => fixedCompletedConj_ne_one w hw (congrArg AlgEquiv.toRingEquiv h)
  have hfix (r : Kᵥ) : star (algebraMap Kᵥ L𝓌 r) = algebraMap Kᵥ L𝓌 r :=
    fixedCompletedConj_completionInclusion w hw (realPlace w) r
  have ht (x : L𝓌) : algebraMap Kᵥ L𝓌 (Algebra.trace Kᵥ L𝓌 x) = x + star x :=
    fixedCompletion_trace w hw (realPlace w) x
  have hn (x : L𝓌) : algebraMap Kᵥ L𝓌 (Algebra.norm Kᵥ x) = star x * x := by
    rw [quadratic_norm_eq_product c hc hdeg, mul_comm]
    rfl
  obtain ⟨O,hO,hmeas,ν,hν,hgauge,hnull,hinv⟩ := nonsplit_markedFrame_local B hB N hN z hz
    hfix ht hn hdeg τ hτ μK μL μβ htrace hmod
  rw [traceGauge_fixedMarkedTraceChart] at hgauge
  exact ⟨O,hO,hmeas,ν,hν,⟨τ,μβ,hσ,hτi,hβ,hτ,htrace,hgauge⟩,hnull,hinv⟩

#print axioms liu_actualFixed_markedLocal

end

end Liu.Eq26TopFloor
