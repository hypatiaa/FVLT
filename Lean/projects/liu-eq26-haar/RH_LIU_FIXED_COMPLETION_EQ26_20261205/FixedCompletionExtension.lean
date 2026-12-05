import ConjugateCompletion
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Trace.Basic

/-! Restriction of finite places and the original completed field map at a
fixed CM place. The ramification input belongs to the global ideals. -/

open NumberField IsDedekindDomain Function
open scoped WithZero WithZeroTopology TensorProduct Valued

namespace Liu.FixedCompletion

noncomputable section

section Inclusion

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  (v : FinitePlace K) (w : FinitePlace L)
  [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal]

local notation "V" => v.maximalIdeal
local notation "W" => w.maximalIdeal
local notation "PK" => Liu.TopPlaces.CompletionAt v
local notation "PL" => Liu.TopPlaces.CompletionAt w

/-- The continuous map between the dense local models for the global
inclusion at two places lying over one another. -/
def denseInclusion : WithVal ((V).valuation K) →+* WithVal ((W).valuation L) :=
  algebraMap (WithVal ((V).valuation K)) (WithVal ((W).valuation L))

theorem denseInclusion_continuous : Continuous (denseInclusion v w) :=
  HeightOneSpectrum.uniformContinuous_algebraMap_liesOver K L V W |>.continuous

/-- This completion map is induced by the actual global field embedding. -/
def completionInclusion : PK →+* PL :=
  (HeightOneSpectrum.adicCompletion.equiv L W).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom (denseInclusion v w)
      (denseInclusion_continuous v w)).comp
      (HeightOneSpectrum.adicCompletion.equiv K V).toRingHom)

theorem completionInclusion_embedding (x : K) :
    completionInclusion v w (FinitePlace.embedding V x) =
      FinitePlace.embedding W (algebraMap K L x) := by
  apply (HeightOneSpectrum.adicCompletion.equiv L W).injective
  change UniformSpace.Completion.mapRingHom (denseInclusion v w)
      (denseInclusion_continuous v w) (↑((WithVal.equiv ((V).valuation K)).symm x)) =
    ↑((denseInclusion v w) ((WithVal.equiv ((V).valuation K)).symm x))
  exact UniformSpace.Completion.mapRingHom_coe (denseInclusion_continuous v w) _

theorem completionInclusion_continuous : Continuous (completionInclusion v w) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L W).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K V))

/-- The ramification index formula on global elements extends to the
actual completed fields, with the original two discrete valuations. -/
theorem completionInclusion_valuation (x : PK) :
    (Valued.v (completionInclusion v w x) : ℤᵐ⁰) =
      (Valued.v x : ℤᵐ⁰) ^ (W).asIdeal.ramificationIdx (𝓞 K) := by
  have hd : DenseRange (FinitePlace.embedding V) := HeightOneSpectrum.denseRange_algebraMap K V
  have hL : Continuous (Valued.v : PL → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective L W)
  have hK : Continuous (Valued.v : PK → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective K V)
  have hh : (fun y => Valued.v (completionInclusion v w y)) ∘ FinitePlace.embedding V =
      (fun y => (Valued.v (R := PK) y : ℤᵐ⁰) ^ (W).asIdeal.ramificationIdx (𝓞 K)) ∘
        FinitePlace.embedding V := by
    funext y
    change (Valued.v (completionInclusion v w (FinitePlace.embedding V y)) : ℤᵐ⁰) =
      (Valued.v (FinitePlace.embedding V y) : ℤᵐ⁰) ^ _
    rw [completionInclusion_embedding]
    simp only [FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe]
    exact (HeightOneSpectrum.valuation_liesOver L V W y).symm
  exact congrFun (hd.equalizer (hL.comp (completionInclusion_continuous v w)) (hK.pow _) hh) x

/-- No new ramification-index factor appears upon completion. -/
theorem completionInclusion_unramified_value (he : (W).asIdeal.ramificationIdx (𝓞 K) = 1)
    (x : PK) :
    (Valued.v (completionInclusion v w x) : ℤᵐ⁰) = (Valued.v x : ℤᵐ⁰) := by
  rw [completionInclusion_valuation, he, pow_one]

/-- The prescribed original valuation rings respect the completed inclusion. -/
theorem completionInclusion_unramified_integer_iff (he : (W).asIdeal.ramificationIdx (𝓞 K) = 1)
    (x : PK) :
    completionInclusion v w x ∈ Liu.TopPlaces.CompletionIntegers w ↔
      x ∈ Liu.TopPlaces.CompletionIntegers v := by
  change (Valued.v (completionInclusion v w x) : ℤᵐ⁰) ≤ 1 ↔ (Valued.v x : ℤᵐ⁰) ≤ 1
  rw [completionInclusion_unramified_value _ _ he]

/-- The completion map restricts to the original integer rings. -/
def completionIntegersInclusion (he : (W).asIdeal.ramificationIdx (𝓞 K) = 1) :
    Liu.TopPlaces.CompletionIntegers v →+* Liu.TopPlaces.CompletionIntegers w :=
  ((completionInclusion v w).comp (Liu.TopPlaces.CompletionIntegers v).subtype).codRestrict _
    (fun x => (completionInclusion_unramified_integer_iff v w he x).mpr x.property)

/-- A uniformizer of the real completion is a uniformizer of the fixed
completion. This is the local unramified equality of maximal ideals. -/
theorem completionIntegers_map_maximalIdeal (he : (W).asIdeal.ramificationIdx (𝓞 K) = 1) :
    Ideal.map (completionIntegersInclusion v w he)
      (IsLocalRing.maximalIdeal (Liu.TopPlaces.CompletionIntegers v)) =
        IsLocalRing.maximalIdeal (Liu.TopPlaces.CompletionIntegers w) := by
  let vk : Valuation PK ℤᵐ⁰ := Valued.v
  let vl : Valuation PL ℤᵐ⁰ := Valued.v
  have hsurjk : Surjective vk := HeightOneSpectrum.valuedAdicCompletion_surjective K V
  have hsurjl : Surjective vl := HeightOneSpectrum.valuedAdicCompletion_surjective L W
  obtain ⟨p, hp⟩ := hsurjk (WithZero.exp (-1 : ℤ))
  let π : Liu.TopPlaces.CompletionIntegers v := ⟨p, by
    change vk p ≤ 1
    simp [hp, ← WithZero.exp_zero]⟩
  have hk : Valuation.IsUniformizer vk π := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hsurjk]
    exact hp
  have hl : Valuation.IsUniformizer vl (completionIntegersInclusion v w he π) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective hsurjl]
    change (Valued.v (completionInclusion v w p) : ℤᵐ⁰) = WithZero.exp (-1 : ℤ)
    exact (completionInclusion_unramified_value v w he p).trans hp
  have hk' : IsLocalRing.maximalIdeal (Liu.TopPlaces.CompletionIntegers v) = Ideal.span {π} :=
    hk.is_generator
  have hl' : IsLocalRing.maximalIdeal (Liu.TopPlaces.CompletionIntegers w) =
      Ideal.span {completionIntegersInclusion v w he π} := hl.is_generator
  rw [hk', hl', Ideal.map_span, Set.image_singleton]

/-- The natural algebra structure uses the original completed inclusion. -/
abbrev completionAlgebra : Algebra PK PL := (completionInclusion v w).toAlgebra

local instance : Algebra PK PL := completionAlgebra v w

local instance completionContinuousSMul : ContinuousSMul PK PL :=
  ⟨by
    change Continuous (fun p : PK × PL => algebraMap PK PL p.1 * p.2)
    exact ((completionInclusion_continuous v w).comp continuous_fst).mul continuous_snd⟩

local instance completionScalarTower : IsScalarTower K PK PL :=
  IsScalarTower.of_algebraMap_eq fun x => (completionInclusion_embedding v w x).symm

/-- The original global extension bounds the relative completed degree.
The tensor map has dense image containing the global coefficients;
its image is closed because it is finite-dimensional. -/
theorem completion_finrank_le [FiniteDimensional K L] :
    Module.finrank PK PL ≤ Module.finrank K L := by
  let f : PK ⊗[K] L →ₗ[PK] PL :=
    (Algebra.TensorProduct.lift (Algebra.algHom PK PK PL) (Algebra.algHom K L PL)
      (fun _ _ => mul_comm _ _)).toLinearMap
  have hdense : DenseRange f := by
    apply (HeightOneSpectrum.denseRange_algebraMap L W).mono
    rintro _ ⟨y, rfl⟩
    exact ⟨1 ⊗ₜ y, by simp [f, Algebra.algHom]⟩
  have hsurj : Surjective f := by
    rw [← Set.range_eq_univ, ← f.coe_range, ← f.range.closed_of_finiteDimensional.closure_eq]
    exact hdense.closure_range
  simpa only [Module.finrank_baseChange] using LinearMap.finrank_le_finrank_of_surjective hsurj

end Inclusion

section FixedPlace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

local notation "E₀" => maximalRealSubfield E

variable (w : FinitePlace E) (hw : Liu.TopPlaces.conjugatePlace w = w)

local notation "Lw" => Liu.TopPlaces.CompletionAt w

/-- Contract the original finite place to the ring of integers of the
maximal real subfield. -/
def realPlace : FinitePlace E₀ :=
  FinitePlace.mk (w.maximalIdeal.under (𝓞 E₀))

instance realPlace_liesOver :
    w.maximalIdeal.asIdeal.LiesOver (realPlace w).maximalIdeal.asIdeal := by
  rw [realPlace, FinitePlace.maximalIdeal_mk]
  exact ⟨rfl⟩

private def completionPlaceCongr {a b : FinitePlace E} (h : a = b) :
    Liu.TopPlaces.CompletionAt a ≃+* Liu.TopPlaces.CompletionAt b := by
  subst b
  exact RingEquiv.refl _

/-- Actual CM conjugation at a fixed place, as an endomorphism of the one
original completed field. -/
def fixedCompletedConj : Lw ≃+* Lw :=
  (Liu.TopPlaces.completedConjugate w).trans (completionPlaceCongr hw)

theorem fixedCompletedConj_embedding (x : E) :
    fixedCompletedConj w hw (FinitePlace.embedding w.maximalIdeal x) =
      FinitePlace.embedding w.maximalIdeal (IsCMField.complexConj E x) :=
by
  have castEmbedding {v v' : FinitePlace E} (h : v = v') (y : E) :
      completionPlaceCongr h (FinitePlace.embedding v.maximalIdeal y) =
        FinitePlace.embedding v'.maximalIdeal y := by
    cases h
    rfl
  rw [fixedCompletedConj, RingEquiv.trans_apply, Liu.TopPlaces.completedConjugate_embedding]
  exact castEmbedding hw _

/-- The fixed-place completed conjugation is continuous. -/
theorem fixedCompletedConj_continuous : Continuous (fixedCompletedConj w hw) := by
  have hcast {a b : FinitePlace E} (h : a = b) :
      Continuous (completionPlaceCongr h) := by
    cases h
    exact continuous_id
  exact (hcast hw).comp (Liu.TopPlaces.completedConjugate_continuous w)

theorem fixedCompletedConj_valuation (x : Lw) :
    Valued.v (fixedCompletedConj w hw x) = (Valued.v x : ℤᵐ⁰) := by
  have hcast {a b : FinitePlace E} (h : a = b) (y : Liu.TopPlaces.CompletionAt a) :
      Valued.v (completionPlaceCongr h y) = (Valued.v y : ℤᵐ⁰) := by
    cases h
    rfl
  rw [fixedCompletedConj, RingEquiv.trans_apply, hcast]
  exact Liu.TopPlaces.completedConjugate_valuation w x

/-- A residue mover from the global ring of integers remains a unit
residue displacement in the original fixed-place completion. -/
theorem fixedCompletion_residue_mover (a : 𝓞 E)
    (ha : IsCMField.ringOfIntegersComplexConj E a - a ∉ w.maximalIdeal.asIdeal) :
    ∃ x : Lw, (Valued.v x : ℤᵐ⁰) ≤ 1 ∧ Valued.v (x - fixedCompletedConj w hw x) = 1 := by
  let y := IsCMField.ringOfIntegersComplexConj E a - a
  refine ⟨FinitePlace.embedding w.maximalIdeal (algebraMap (𝓞 E) E a), ?_, ?_⟩
  · simpa only [FinitePlace.embedding_apply, HeightOneSpectrum.adicCompletion.valued_coe]
      using w.maximalIdeal.valuation_le_one (K := E) a
  · rw [fixedCompletedConj_embedding, ← map_sub]
    have hy : algebraMap (𝓞 E) E y =
        IsCMField.complexConj E (algebraMap (𝓞 E) E a) - algebraMap (𝓞 E) E a := rfl
    rw [← neg_sub, ← hy, map_neg, Valuation.map_neg, FinitePlace.embedding_apply,
      HeightOneSpectrum.adicCompletion.valued_coe]
    apply le_antisymm (w.maximalIdeal.valuation_le_one (K := E) y)
    exact le_of_not_gt (fun h => ha ((w.maximalIdeal.valuation_lt_one_iff_mem (K := E) y).mp h))

theorem fixedCompletedConj_involutive : Involutive (fixedCompletedConj w hw) := by
  intro x
  have hd : DenseRange (FinitePlace.embedding w.maximalIdeal) :=
    HeightOneSpectrum.denseRange_algebraMap E w.maximalIdeal
  have h := fixedCompletedConj_continuous w hw
  refine congrFun (hd.equalizer (h.comp h) continuous_id ?_) x
  funext y
  simp only [Function.comp_apply, id_eq, fixedCompletedConj_embedding,
    IsCMField.complexConj_apply_apply]

theorem fixedCompletedConj_ne_one : fixedCompletedConj w hw ≠ RingEquiv.refl _ := by
  intro he
  apply IsCMField.complexConj_ne_one E
  apply AlgEquiv.ext
  intro y
  apply (FinitePlace.embedding w.maximalIdeal).injective
  rw [← fixedCompletedConj_embedding w hw y, he]
  rfl

/-- The completion of the maximal real subfield is fixed by completed
conjugation, by equality on its dense global subfield. -/
theorem fixedCompletedConj_completionInclusion (v : FinitePlace E₀)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (x : Liu.TopPlaces.CompletionAt (E := E₀) v) :
    fixedCompletedConj w hw (completionInclusion (K := E₀) (L := E) v w x) =
      completionInclusion (K := E₀) (L := E) v w x := by
  have hd : DenseRange (FinitePlace.embedding v.maximalIdeal) :=
    HeightOneSpectrum.denseRange_algebraMap E₀ v.maximalIdeal
  have h := completionInclusion_continuous (K := E₀) (L := E) v w
  refine congrFun (hd.equalizer ((fixedCompletedConj_continuous w hw).comp h) h ?_) x
  funext y
  simp only [Function.comp_apply, completionInclusion_embedding, fixedCompletedConj_embedding]
  exact congrArg (FinitePlace.embedding w.maximalIdeal) ((IsCMField.complexConj E).commutes y)

include hw in
/-- A fixed finite place has completed degree two over the completion
of the actual maximal real subfield. The completed CM involution rules
out the collapsed degree-one case. -/
theorem fixedCompletion_finrank (v : FinitePlace E₀)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] :
    letI := completionAlgebra (K := E₀) (L := E) v w
    Module.finrank (Liu.TopPlaces.CompletionAt (E := E₀) v) Lw = 2 := by
  let _ := completionAlgebra (K := E₀) (L := E) v w
  let _ := completionContinuousSMul (K := E₀) (L := E) v w
  let _ := completionScalarTower (K := E₀) (L := E) v w
  have hu := completion_finrank_le (K := E₀) (L := E) v w
  rw [Algebra.IsQuadraticExtension.finrank_eq_two E₀ E] at hu
  have h₀ : 0 < Module.finrank (Liu.TopPlaces.CompletionAt (E := E₀) v) Lw := Module.finrank_pos
  have h₁ : Module.finrank (Liu.TopPlaces.CompletionAt (E := E₀) v) Lw ≠ 1 := by
    intro h
    have hs := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).surjective
    apply fixedCompletedConj_ne_one w hw
    apply RingEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := hs x
    exact fixedCompletedConj_completionInclusion w hw v y
  omega

/-- The actual CM involution is the nonidentity completed automorphism
over the original real-place completion. -/
def fixedCompletedAlgConj (v : FinitePlace E₀)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] :
    letI := completionAlgebra (K := E₀) (L := E) v w
    Lw ≃ₐ[Liu.TopPlaces.CompletionAt (E := E₀) v] Lw :=
  letI := completionAlgebra (K := E₀) (L := E) v w
  { fixedCompletedConj w hw with
    commutes' := fixedCompletedConj_completionInclusion w hw v }

/-- The trace in the actual fixed extension is the trace chart sum of
the original completed coordinate and its conjugate. -/
theorem fixedCompletion_trace (v : FinitePlace E₀)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] (x : Lw) :
    letI := completionAlgebra (K := E₀) (L := E) v w
    completionInclusion (K := E₀) (L := E) v w
      (Algebra.trace (Liu.TopPlaces.CompletionAt (E := E₀) v) Lw x) = x + fixedCompletedConj w hw x := by
  classical
  let Kv := Liu.TopPlaces.CompletionAt (E := E₀) v
  let _ := completionAlgebra (K := E₀) (L := E) v w
  let _ := completionContinuousSMul (K := E₀) (L := E) v w
  let _ := completionScalarTower (K := E₀) (L := E) v w
  let _ : Algebra.IsQuadraticExtension Kv Lw := ⟨fixedCompletion_finrank w hw v⟩
  let _ : CharZero Kv := charZero_of_inj_zero fun n hn => by
    have hz : FinitePlace.embedding v.maximalIdeal (n : E₀) =
        FinitePlace.embedding v.maximalIdeal 0 := by simpa only [map_natCast, map_zero] using hn
    have hn' : (n : E₀) = 0 := (FinitePlace.embedding v.maximalIdeal).injective hz
    exact Nat.cast_eq_zero.mp hn'
  let σ : Lw ≃ₐ[Kv] Lw := fixedCompletedAlgConj w hw v
  have hσ : (1 : Lw ≃ₐ[Kv] Lw) ≠ σ := by
    intro he
    apply fixedCompletedConj_ne_one w hw
    exact congrArg AlgEquiv.toRingEquiv he.symm
  have hcard : Fintype.card (Lw ≃ₐ[Kv] Lw) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have huniv : (Finset.univ : Finset (Lw ≃ₐ[Kv] Lw)) = {1, σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard]
    simp [hσ]
  change algebraMap Kv Lw (Algebra.trace Kv Lw x) = _
  rw [trace_eq_sum_automorphisms, huniv]
  simp [hσ]
  rfl

end FixedPlace

end

#print axioms completionInclusion_embedding
#print axioms completionInclusion_valuation
#print axioms completionInclusion_unramified_value
#print axioms completionInclusion_unramified_integer_iff
#print axioms completionIntegers_map_maximalIdeal
#print axioms fixedCompletedConj_embedding
#print axioms fixedCompletedConj_valuation
#print axioms fixedCompletion_residue_mover
#print axioms fixedCompletedConj_involutive
#print axioms fixedCompletedConj_ne_one
#print axioms fixedCompletedConj_completionInclusion
#print axioms fixedCompletion_finrank
#print axioms fixedCompletion_trace

end Liu.FixedCompletion

