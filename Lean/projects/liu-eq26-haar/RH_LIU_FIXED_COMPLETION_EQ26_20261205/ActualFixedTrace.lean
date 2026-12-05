import RelativeUnramified
import FixedCompletionExtension
import CompactPlaceIntegers
import QuadraticIntegralTrace
import SharedValuationNorm

/-! The trace chart uses the original fixed-place completion and the
valuation integer rings on both sides of the completed inclusion. -/

open NumberField IsDedekindDomain Set MeasureTheory MeasureTheory.Measure
open scoped WithZero Valued NNReal ENNReal

namespace Liu.FixedCompletion

set_option linter.style.haveILetI false

noncomputable section

private def commonScale : ℤᵐ⁰ →*₀ ℝ≥0 :=
  WithZeroMulInt.toNNReal (e := 2) (by norm_num)

private theorem commonScale_strictMono : StrictMono commonScale :=
  WithZeroMulInt.toNNReal_strictMono (e := 2) (by norm_num)

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable (w : FinitePlace E) (hw : Liu.TopPlaces.conjugatePlace w = w)

local notation "E₀" => maximalRealSubfield E
local notation "Kᵥ" => PlaceField (realPlace w)
local notation "L𝓌" => PlaceField w
local notation "O₀" => PlaceIntegers (realPlace w)
local notation "O₁" => PlaceIntegers w
local notation "A" => completionAlgebra (K := E₀) (L := E) (realPlace w) w

variable {d q : ℕ} (hd : d % 18480 = 9239) (hq : 0 < q) (hq₀ : 18480 ∣ q)
  {t ζ : E} (ht : t ^ 2 = -(d : E)) (hζ : IsPrimitiveRoot ζ q)

include hw hd hq hq₀ ht hζ

/-- The completed degree and the equality of local maximal ideals for Liu's
fixed place, with the relative index calculated from the actual progression. -/
theorem liu_actualFixed_unramifiedQuadratic :
    letI := A
    Module.finrank Kᵥ L𝓌 = 2 ∧
    ∃ f : O₀ →+* O₁, (∀ x : O₀, ((f x : O₁) : L𝓌) = algebraMap Kᵥ L𝓌 (x : Kᵥ)) ∧
      Ideal.map f (IsLocalRing.maximalIdeal O₀) = IsLocalRing.maximalIdeal O₁ := by
  letI := A
  have he := liu_finitePlace_ramificationIdx_eq_one hd hq hq₀ ht hζ w
  exact ⟨fixedCompletion_finrank w hw (realPlace w),
    completionIntegersInclusion (realPlace w) w he, fun _ => rfl,
    completionIntegers_map_maximalIdeal (realPlace w) w he⟩

/-- The first coordinate is the field trace and the second ranges along its
kernel. The product of the original integer rings maps onto the original
integer ring in the quadratic completion. -/
theorem liu_actualFixed_integralTraceChart :
    letI := A
    ∃ e : (Kᵥ × Kᵥ) ≃ₗ[Kᵥ] L𝓌,
      (∀ p, Algebra.trace Kᵥ L𝓌 (e p) = p.1) ∧
      (∀ p, e p ∈ O₁ ↔ p.1 ∈ O₀ ∧ p.2 ∈ O₀) ∧
      Continuous e ∧ Continuous e.symm := by
  letI := A
  have he := liu_finitePlace_ramificationIdx_eq_one hd hq hq₀ ht hζ w
  have hv (x : Kᵥ) : (Valued.v (algebraMap Kᵥ L𝓌 x) : ℤᵐ⁰) = Valued.v x :=
    completionInclusion_unramified_value (realPlace w) w he x
  let nK := sharedNormedField Kᵥ commonScale commonScale_strictMono
  let nL := sharedNormedField L𝓌 commonScale commonScale_strictMono
  letI : NontriviallyNormedField Kᵥ := nK
  letI : NontriviallyNormedField L𝓌 := nL
  letI : NormedField Kᵥ := nK.toNormedField
  letI : NormedField L𝓌 := nL.toNormedField
  letI := sharedNormedAlgebra (K := Kᵥ) (L := L𝓌) commonScale commonScale_strictMono hv
  letI := sharedNorm_isUltrametric L𝓌 commonScale commonScale_strictMono
  have hdeg := fixedCompletion_finrank w hw (realPlace w)
  letI : Algebra.IsQuadraticExtension Kᵥ L𝓌 := ⟨hdeg⟩
  let c := fixedCompletedAlgConj w hw (realPlace w)
  have hcN (x : L𝓌) : ‖c x‖ = ‖x‖ := by
    rw [sharedNorm_formula, sharedNorm_formula]
    exact congrArg (fun y : ℤᵐ⁰ => (commonScale y : ℝ)) (fixedCompletedConj_valuation w hw x)
  have hcI (x : L𝓌) : c (c x) = x := fixedCompletedConj_involutive w hw x
  have htr (x : L𝓌) : algebraMap Kᵥ L𝓌 (Algebra.trace Kᵥ L𝓌 x) = x + c x :=
    fixedCompletion_trace w hw (realPlace w) x
  obtain ⟨a, ha⟩ := liu_finitePlace_residue_mover hd hq hq₀ ht hζ w
  obtain ⟨x, hx, hmove⟩ := fixedCompletion_residue_mover w hw a ha
  have hxn : ‖x‖ ≤ 1 := (sharedNorm_unitBall L𝓌 commonScale commonScale_strictMono x).mpr hx
  have hmn : ‖x - c x‖ = 1 := by
    rw [sharedNorm_formula]
    change (commonScale (Valued.v (x - fixedCompletedConj w hw x)) : ℝ) = 1
    rw [hmove, map_one, NNReal.coe_one]
  obtain ⟨τ, κ, hτn, hτ, hκn, hκ⟩ := exists_traceOne_and_skewUnit c hcN hcI htr x hxn hmn
  have hκ0 : κ ≠ 0 := norm_pos_iff.mp (by rw [hκn]; exact zero_lt_one)
  let e := traceSkewBasis τ κ hτ hκ hκ0 hdeg
  refine ⟨e, ?_, ?_, e.toContinuousLinearEquiv.continuous,
    e.toContinuousLinearEquiv.symm.continuous⟩
  · intro p
    rw [traceSkewBasis_apply, map_add, map_smul, map_smul, hτ, hκ, smul_eq_mul,
      smul_zero, mul_one, add_zero]
  · intro p
    change ((Valued.v (e p) : ℤᵐ⁰) ≤ 1) ↔
      (Valued.v p.1 : ℤᵐ⁰) ≤ 1 ∧ (Valued.v p.2 : ℤᵐ⁰) ≤ 1
    rw [← sharedNorm_unitBall L𝓌 commonScale commonScale_strictMono,
      ← sharedNorm_unitBall Kᵥ commonScale commonScale_strictMono,
      ← sharedNorm_unitBall Kᵥ commonScale commonScale_strictMono]
    exact traceSkewBasis_integer_iff τ κ hτ hτn hκ hκn hκ0 hdeg (trace_norm_le c hcN htr) p

set_option linter.overlappingInstances false in
/-- Identifying the original compact integer rings fixes the Jacobian of
the original mass-one Haar measures. This is the additive normalization
used in the nonsplit trace-chart computation. -/
theorem liu_actualFixed_traceHaar
    [MeasurableSpace Kᵥ] [BorelSpace Kᵥ] [MeasurableSpace L𝓌] [BorelSpace L𝓌]
    (μ₀ : Measure Kᵥ) [μ₀.IsAddHaarMeasure] [SigmaFinite μ₀]
    (μ₁ : Measure L𝓌) [μ₁.IsAddHaarMeasure]
    (hm₀ : μ₀ (O₀ : Set Kᵥ) = 1) (hm₁ : μ₁ (O₁ : Set L𝓌) = 1) :
    letI := A
    ∃ e : (Kᵥ × Kᵥ) ≃ₗ[Kᵥ] L𝓌,
      (∀ p, Algebra.trace Kᵥ L𝓌 (e p) = p.1) ∧
      (∀ p, e p ∈ O₁ ↔ p.1 ∈ O₀ ∧ p.2 ∈ O₀) ∧
      Continuous e ∧ Continuous e.symm ∧ MeasurePreserving e (μ₀.prod μ₀) μ₁ := by
  letI := A
  letI := secondCountable_placeField (realPlace w)
  letI := secondCountable_placeField w
  letI := properSpace_placeField w
  obtain ⟨e, htr, hint, hc, hci⟩ := liu_actualFixed_integralTraceChart w hw hd hq hq₀ ht hζ
  let P := μ₀.prod μ₀
  have hm : Measurable e := hc.measurable
  letI : (Measure.map e P).IsAddHaarMeasure :=
    e.toAddEquiv.isAddHaarMeasure_map P hc hci
  have heq := isAddLeftInvariant_eq_smul (Measure.map e P) μ₁
  have hpre : e ⁻¹' (O₁ : Set L𝓌) = (O₀ : Set Kᵥ) ×ˢ (O₀ : Set Kᵥ) := by
    ext p
    exact hint p
  have hmass := congrArg (fun m : Measure L𝓌 => m (O₁ : Set L𝓌)) heq
  change _ = _ at hmass
  rw [Measure.map_apply hm (isCompact_placeIntegers w).isClosed.measurableSet,
    hpre, Measure.prod_prod, hm₀, mul_one, Measure.smul_apply, hm₁] at hmass
  have hunit : addHaarScalarFactor (Measure.map e P) μ₁ = 1 := by
    apply ENNReal.coe_injective
    simpa using hmass.symm
  exact ⟨e, htr, hint, hc, hci, ⟨hm, by rw [heq, hunit, one_smul]⟩⟩

local instance (u : FinitePlace E) : LocallyCompactSpace (PlaceField u) := by
  letI := properSpace_placeField u
  infer_instance

set_option linter.overlappingInstances false in
/-- The two factors in the live-pivot change of variables have the same
modulus on Liu's original local fields. -/
theorem liu_actualFixed_pivotModulus
    [MeasurableSpace Kᵥ] [BorelSpace Kᵥ] [MeasurableSpace L𝓌] [BorelSpace L𝓌]
    (μ₀ : Measure Kᵥ) [μ₀.IsAddHaarMeasure] [Regular μ₀] [SigmaFinite μ₀]
    (μ₁ : Measure L𝓌) [μ₁.IsAddHaarMeasure] [Regular μ₁]
    (hm₀ : μ₀ (O₀ : Set Kᵥ) = 1) (hm₁ : μ₁ (O₁ : Set L𝓌) = 1) :
    letI := A
    ∀ a : L𝓌ˣ, distribHaarChar L𝓌 a =
      distribHaarChar Kᵥ (Liu.NonsplitTrace.unitFieldNorm (K := Kᵥ) a) := by
  letI := A
  letI := secondCountable_placeField (realPlace w)
  letI := secondCountable_placeField w
  letI := properSpace_placeField (realPlace w)
  letI := properSpace_placeField w
  letI : Algebra.IsQuadraticExtension Kᵥ L𝓌 := ⟨fixedCompletion_finrank w hw (realPlace w)⟩
  obtain ⟨b, _, _, hb, hbi, hbp⟩ := liu_actualFixed_traceHaar w hw hd hq hq₀ ht hζ μ₀ μ₁ hm₀ hm₁
  let m : (Kᵥ × Kᵥ) ≃ᵐ L𝓌 := ⟨b.toEquiv, hb.measurable, hbi.measurable⟩
  let e : L𝓌 ≃ᵐ (Fin 2 → Kᵥ) := m.symm.trans MeasurableEquiv.finTwoArrow.symm
  let basis := (Pi.basisFun Kᵥ (Fin 2)).map ((LinearEquiv.finTwoArrow Kᵥ Kᵥ).trans b)
  have hm : MeasurePreserving m (μ₀.prod μ₀) μ₁ := hbp
  have he : MeasurePreserving e μ₁ (Measure.pi fun _ : Fin 2 => μ₀) :=
    (measurePreserving_finTwoArrow μ₀).symm.comp hm.symm
  intro a
  apply Liu.NonsplitTrace.haarModulus_eq_unitFieldNorm basis μ₀ μ₁ e he _ a (O₀ : Set Kᵥ)
  · rw [hm₀]; exact one_ne_zero
  · rw [hm₀]; exact ENNReal.one_ne_top
  · intro x i
    rw [Module.Basis.map_repr]
    fin_cases i <;> rfl

#print axioms liu_actualFixed_unramifiedQuadratic
#print axioms liu_actualFixed_integralTraceChart
#print axioms liu_actualFixed_traceHaar
#print axioms liu_actualFixed_pivotModulus

end

end Liu.FixedCompletion
