import CompletionTopTypes
import FixedCompletionExtension
import CompactPlaceIntegers
import Mathlib.Topology.Algebra.IsOpenUnits

/-! The involution on a Liu place orbit is completed CM conjugation,
with the split pair and fixed-place descriptions recovered on the same
coefficient ring. -/

open Function IsDedekindDomain NumberField MeasureTheory Set Topology TopologicalSpace
open Liu.TopPlaces Liu.FixedCompletion

namespace Liu.Eq26TopFloor

set_option linter.style.haveILetI false

noncomputable section

variable {E : Type*} [Field E] [NumberField E]

private def placeCast {w v : FinitePlace E} (h : w = v) : CompletionAt w ≃+* CompletionAt v := by
  subst v
  exact RingEquiv.refl _

private theorem placeCast_continuous {w v : FinitePlace E} (h : w = v) :
    Continuous (placeCast h) := by
  subst v
  exact continuous_id

private theorem placeCast_embedding {w v : FinitePlace E} (h : w = v) (x : E) :
    placeCast h (FinitePlace.embedding w.maximalIdeal x) =
      FinitePlace.embedding v.maximalIdeal x := by
  subst v
  rfl

private theorem placeCast_apply_family {I : Type*} (f : I → FinitePlace E)
    (x : ∀ i, CompletionAt (f i)) {i j : I} (h : i = j) :
    placeCast (congrArg f h) (x i) = x j := by
  subst j
  rfl

/-- The original valuation ring is the Haar normalization cell. -/
def completionIntegerCell (w : FinitePlace E) : PositiveCompacts (CompletionAt w) where
  carrier := ((CompletionIntegers w).toSubring : Set (CompletionAt w))
  isCompact' := isCompact_placeIntegers w
  interior_nonempty' := by
    have hopen : IsOpen ((CompletionIntegers w).toSubring : Set (CompletionAt w)) :=
      Valued.isOpen_valuationSubring _
    rw [hopen.interior_eq]
    exact ⟨0, (CompletionIntegers w).toSubring.zero_mem⟩

/-- Additive Haar assigning mass one to the original integer ring. -/
abbrev completionIntegerHaar (w : FinitePlace E)
    [MeasurableSpace (CompletionAt w)] [BorelSpace (CompletionAt w)] : Measure (CompletionAt w) :=
  Measure.addHaarMeasure (completionIntegerCell w)

theorem completionIntegerHaar_self (w : FinitePlace E)
    [MeasurableSpace (CompletionAt w)] [BorelSpace (CompletionAt w)] :
    completionIntegerHaar w (CompletionIntegers w : Set (CompletionAt w)) = 1 := by
  change Measure.addHaarMeasure (completionIntegerCell w) (completionIntegerCell w) = 1
  exact Measure.addHaarMeasure_self

variable [IsCMField E]

/-- On a fixed factor the involution is the actual completed CM field
involution. -/
@[instance_reducible] def fixedCompletionStarRing (w : FinitePlace E)
    (h : conjugatePlace w = w) : StarRing (CompletionAt w) where
  star := fixedCompletedConj w h
  star_involutive := fixedCompletedConj_involutive w h
  star_mul a b := by
    rw [map_mul, mul_comm]
  star_add a b := map_add (fixedCompletedConj w h) a b

theorem fixedCompletionContinuousStar (w : FinitePlace E) (h : conjugatePlace w = w) :
    letI := fixedCompletionStarRing w h
    ContinuousStar (CompletionAt w) := by
  letI := fixedCompletionStarRing w h
  exact ⟨fixedCompletedConj_continuous w h⟩

private theorem completedConjugate_twice (w : FinitePlace E) (x : CompletionAt w) :
    placeCast (conjugatePlace_involution w)
      (completedConjugate (conjugatePlace w) (completedConjugate w x)) = x := by
  have hd : DenseRange (FinitePlace.embedding w.maximalIdeal) :=
    HeightOneSpectrum.denseRange_algebraMap E w.maximalIdeal
  have hc : Continuous (fun x : CompletionAt w => placeCast (conjugatePlace_involution w)
      (completedConjugate (conjugatePlace w) (completedConjugate w x))) :=
    (placeCast_continuous _).comp ((completedConjugate_continuous _).comp
      (completedConjugate_continuous _))
  refine congrFun (hd.equalizer hc continuous_id ?_) x
  funext y
  simp only [comp_apply, id_eq, completedConjugate_embedding, AlgEquiv.coe_toRingEquiv,
    IsCMField.complexConj_apply_apply, placeCast_embedding]

private theorem completedConjugate_inverse_apply (w : FinitePlace E)
    (x : CompletionAt (conjugatePlace w)) :
    (completedConjugate w).symm x =
      placeCast (conjugatePlace_involution w) (completedConjugate (conjugatePlace w) x) := by
  obtain ⟨y, rfl⟩ := (completedConjugate w).surjective x
  rw [RingEquiv.symm_apply_apply, completedConjugate_twice]

theorem completedConjugate_inverse_continuous (w : FinitePlace E) :
    Continuous ((completedConjugate w).symm) := by
  rw [show (⇑(completedConjugate w).symm) = fun x =>
    placeCast (conjugatePlace_involution w) (completedConjugate (conjugatePlace w) x) from
      funext (completedConjugate_inverse_apply w)]
  exact (placeCast_continuous _).comp (completedConjugate_continuous _)

variable (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)

/-- The conjugate index of one of the actual places in an orbit. -/
abbrev orbitConjIndex {o : PlaceOrbit S stable} (w : PlacesInOrbit S stable o) :
    PlacesInOrbit S stable o :=
  ⟨⟨conjugatePlace w.val.val, stable _ w.val.property⟩,
    ((same_placeOrbit_iff S stable w.val _).2 (Or.inr rfl)).symm.trans w.property⟩

@[simp] theorem orbitConjIndex_twice {o : PlaceOrbit S stable} (w : PlacesInOrbit S stable o) :
    orbitConjIndex S stable (orbitConjIndex S stable w) = w :=
  Subtype.ext (selectedConj_apply_apply S stable w.val)

theorem orbitConjIndex_place {o : PlaceOrbit S stable} (w : PlacesInOrbit S stable o) :
    (orbitConjIndex S stable w).val.val = conjugatePlace w.val.val := rfl

variable {S stable}

theorem orbitCompletion_secondCountable (o : PlaceOrbit S stable) :
    SecondCountableTopology (orbitCompletion S stable o) := by
  letI : ∀ w : PlacesInOrbit S stable o, SecondCountableTopology (CompletionAt w.val.val) :=
    fun w => secondCountable_placeField w.val.val
  infer_instance

theorem orbitCompletion_isOpenUnits (o : PlaceOrbit S stable) :
    IsOpenUnits (orbitCompletion S stable o) := by
  refine ⟨?_⟩
  let π : (orbitCompletion S stable o)ˣ ≃ₜ* (∀ w : PlacesInOrbit S stable o, (CompletionAt w.val.val)ˣ) :=
    ContinuousMulEquiv.piUnits
  have h : IsOpenEmbedding (fun f : ∀ w : PlacesInOrbit S stable o, (CompletionAt w.val.val)ˣ =>
      fun w => (f w : CompletionAt w.val.val)) :=
    IsOpenEmbedding.piMap fun _ => IsOpenUnits.isOpenEmbedding_unitsVal
  exact h.comp π.toHomeomorph.isOpenEmbedding

/-- Send each actual coordinate to its conjugate coordinate by completed
conjugation, viewed from the destination coordinate. -/
def completionOrbitConj {o : PlaceOrbit S stable} (x : orbitCompletion S stable o) :
    orbitCompletion S stable o :=
  fun w => (completedConjugate w.val.val).symm (x (orbitConjIndex S stable w))

private theorem cast_apply_family {I : Type*} {A : I → Type*} (x : ∀ i, A i)
    {i j : I} (h : i = j) : cast (congrArg A h) (x i) = x j := by
  subst j
  rfl

omit [IsCMField E] in
private theorem cast_completion_eq_placeCast {v w : FinitePlace E} (h : v = w)
    (x : CompletionAt v) :
    cast (congrArg (fun w => CompletionAt w) h) x = placeCast h x := by
  subst w
  rfl

private theorem dependentConj_involutive {I : Type*} {A : I → Type*} (σ : I → I)
    (hσ : Involutive σ) (c : ∀ i, A i ≃ A (σ i))
    (hc : ∀ i y, cast (congrArg A (hσ i)) (c (σ i) (c i y)) = y) :
    Involutive (fun (x : ∀ i, A i) i => (c i).symm (x (σ i))) := by
  intro x
  funext i
  apply (c i).injective
  apply (c (σ i)).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply (Equiv.cast (congrArg A (hσ i))).injective
  change cast (congrArg A (hσ i)) (x (σ (σ i))) =
    cast (congrArg A (hσ i)) (c (σ i) (c i (x i)))
  rw [cast_apply_family x (hσ i), hc]

theorem completionOrbitConj_involutive {o : PlaceOrbit S stable} :
    Involutive (completionOrbitConj (S := S) (stable := stable) (o := o)) := by
  refine dependentConj_involutive (orbitConjIndex S stable) (orbitConjIndex_twice S stable)
    (fun w : PlacesInOrbit S stable o => (completedConjugate w.val.val).toEquiv) ?_
  intro w y
  change cast (congrArg (fun v => CompletionAt v) (conjugatePlace_involution w.val.val))
    (completedConjugate (conjugatePlace w.val.val) (completedConjugate w.val.val y)) = y
  rw [cast_completion_eq_placeCast]
  exact completedConjugate_twice w.val.val y

/-- The actual star on the whole orbit retains the original coefficient rings. -/
@[instance_reducible] def orbitCompletionStarRing (o : PlaceOrbit S stable) :
    StarRing (orbitCompletion S stable o) where
  star := completionOrbitConj
  star_involutive := completionOrbitConj_involutive
  star_mul a b := by
    funext w
    change (completedConjugate w.val.val).symm
      (a (orbitConjIndex S stable w) * b (orbitConjIndex S stable w)) = _
    rw [map_mul]
    exact mul_comm _ _
  star_add a b := by
    funext w
    change (completedConjugate w.val.val).symm
      (a (orbitConjIndex S stable w) + b (orbitConjIndex S stable w)) = _
    exact map_add _ _ _

theorem orbitCompletionStar_continuous (o : PlaceOrbit S stable) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    Continuous (star : orbitCompletion S stable o → orbitCompletion S stable o) := by
  change Continuous (completionOrbitConj (S := S) (stable := stable) (o := o))
  exact continuous_pi fun w => (completedConjugate_inverse_continuous w.val.val).comp (continuous_apply _)

theorem orbitCompletionContinuousStar (o : PlaceOrbit S stable) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    ContinuousStar (orbitCompletion S stable o) := by
  letI := orbitCompletionStarRing (S := S) (stable := stable) o
  exact ⟨orbitCompletionStar_continuous o⟩

theorem orbitCompletionStar_embedding (o : PlaceOrbit S stable) (x : E) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) o
    star (orbitCompletionEmbedding S stable o x) =
      orbitCompletionEmbedding S stable o (IsCMField.complexConj E x) := by
  funext w
  apply (completedConjugate w.val.val).injective
  change (completedConjugate w.val.val) ((completedConjugate w.val.val).symm
    (FinitePlace.embedding (conjugatePlace w.val.val).maximalIdeal x)) =
    (completedConjugate w.val.val)
      (FinitePlace.embedding w.val.val.maximalIdeal (IsCMField.complexConj E x))
  rw [RingEquiv.apply_symm_apply, completedConjugate_embedding]
  exact congrArg (FinitePlace.embedding (conjugatePlace w.val.val).maximalIdeal)
    (IsCMField.complexConj_apply_apply E x).symm

variable (S stable) (w : Selected S)

theorem splitCompletionPair_continuous (h : conjugatePlace w.val ≠ w.val) :
    Continuous (splitCompletionPair S stable w h) := by
  rw [show (⇑(splitCompletionPair S stable w h)) = fun x =>
    (x (pairFirst S stable w), (completedConjugate w.val).symm (x (pairSecond S stable w))) from
      funext (splitCompletionPair_apply S stable w h)]
  exact (continuous_apply _).prodMk ((completedConjugate_inverse_continuous w.val).comp
    (continuous_apply _))

theorem splitCompletionPair_inverse_continuous (h : conjugatePlace w.val ≠ w.val) :
    Continuous ((splitCompletionPair S stable w h).symm) := by
  apply continuous_pi
  intro a
  obtain ⟨b, rfl⟩ := (actualPairIndex S stable w h).surjective a
  let ξ := splitCompletionPair S stable w h
  cases b
  · change Continuous (fun p => ξ.symm p (pairFirst S stable w))
    have hf : (fun p => ξ.symm p (pairFirst S stable w)) = Prod.fst :=
      funext (fun p => congrArg Prod.fst (ξ.apply_symm_apply p))
    rw [hf]
    exact continuous_fst
  · change Continuous (fun p => ξ.symm p (pairSecond S stable w))
    have hf : (fun p => ξ.symm p (pairSecond S stable w)) =
        fun p => completedConjugate w.val p.2 := by
      funext p
      apply (completedConjugate w.val).symm.injective
      rw [RingEquiv.symm_apply_apply]
      exact congrArg Prod.snd (ξ.apply_symm_apply p)
    rw [hf]
    exact (completedConjugate_continuous w.val).comp continuous_snd

theorem splitCompletionPair_star (h : conjugatePlace w.val ≠ w.val)
    (x : orbitCompletion S stable (orbitOf S stable w)) :
    letI := orbitCompletionStarRing (S := S) (stable := stable) (orbitOf S stable w)
    splitCompletionPair S stable w h (star x) = (splitCompletionPair S stable w h x).swap := by
  rw [splitCompletionPair_apply, splitCompletionPair_apply]
  apply Prod.ext
  · rfl
  · change (completedConjugate w.val).symm
      ((completionOrbitConj x) (orbitConjIndex S stable (pairFirst S stable w))) = x (pairFirst S stable w)
    change completionOrbitConj (completionOrbitConj x) (pairFirst S stable w) = _
    rw [completionOrbitConj_involutive]

theorem fixedPlaceIndex_eq (h : conjugatePlace w.val = w.val)
    (a : PlacesInOrbit S stable (orbitOf S stable w)) : a = pairFirst S stable w := by
  apply Subtype.ext
  rcases (same_placeOrbit_iff S stable w a.val).1 a.property.symm with ha | ha
  · exact ha
  · exact Subtype.ext (ha.trans h)

/-- A fixed orbit is evaluation at its original place, rather than a
separately chosen model of that local field. -/
def fixedCompletionSingle (h : conjugatePlace w.val = w.val) :
    orbitCompletion S stable (orbitOf S stable w) ≃+* CompletionAt w.val where
  toFun x := x (pairFirst S stable w)
  invFun x a := placeCast (congrArg (fun v => v.val.val) (fixedPlaceIndex_eq S stable w h a).symm) x
  left_inv x := funext fun a => placeCast_apply_family (fun v => v.val.val) x
    (fixedPlaceIndex_eq S stable w h a).symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem fixedCompletionSingle_continuous (h : conjugatePlace w.val = w.val) :
    Continuous (fixedCompletionSingle S stable w h) := continuous_apply _

theorem fixedCompletionSingle_inverse_continuous (h : conjugatePlace w.val = w.val) :
    Continuous ((fixedCompletionSingle S stable w h).symm) :=
  continuous_pi fun _ => placeCast_continuous _

private theorem completedConjugate_inverse_fixed (w₀ : FinitePlace E)
    (h : conjugatePlace w₀ = w₀) (t : CompletionAt (conjugatePlace w₀)) :
    (completedConjugate w₀).symm t =
      (fixedCompletedConj (E := E) w₀ h) (placeCast h t) := by
  have hcc (y : CompletionAt w₀) :
      fixedCompletedConj w₀ h y = placeCast h (completedConjugate w₀ y) := rfl
  apply (completedConjugate w₀).injective
  apply (placeCast h).injective
  rw [RingEquiv.apply_symm_apply, ← hcc, fixedCompletedConj_involutive]

set_option maxHeartbeats 450000 in
theorem fixedCompletionSingle_star (h : conjugatePlace w.val = w.val)
    (x : orbitCompletion S stable (orbitOf S stable w)) :
    let c : CompletionAt w.val → CompletionAt w.val := fixedCompletedConj w.val h
    let eval : orbitCompletion S stable (orbitOf S stable w) → CompletionAt w.val :=
      fixedCompletionSingle S stable w h
    eval (completionOrbitConj x) = c (eval x) := by
  let a := pairFirst S stable w
  have hcast : placeCast h (x (orbitConjIndex S stable a)) = x a :=
    placeCast_apply_family (fun v : PlacesInOrbit S stable (orbitOf S stable w) => v.val.val) x
      (fixedPlaceIndex_eq S stable w h (orbitConjIndex S stable a))
  exact (completedConjugate_inverse_fixed w.val h (x (orbitConjIndex S stable a))).trans
    (congrArg (fixedCompletedConj w.val h).toEquiv.toFun hcast)

theorem fixedCompletionSingle_mem_integers (h : conjugatePlace w.val = w.val)
    (x : orbitCompletion S stable (orbitOf S stable w)) :
    fixedCompletionSingle S stable w h x ∈ CompletionIntegers w.val ↔
      x ∈ orbitIntegerRing S stable (orbitOf S stable w) := by
  constructor
  · intro hx a
    rw [fixedPlaceIndex_eq S stable w h a]
    exact hx
  · intro hx
    exact hx (pairFirst S stable w)

end

#print axioms orbitCompletionStarRing
#print axioms orbitCompletionStar_embedding
#print axioms splitCompletionPair_star
#print axioms fixedCompletionSingle_star
#print axioms fixedCompletionSingle_mem_integers

end Liu.Eq26TopFloor
