import TopPlaceIndex
import Mathlib.Topology.Algebra.UniformRing

/-! The CM involution transports the defining valuation, hence also the
completed field, at a conjugate finite place. -/

open NumberField IsDedekindDomain
open scoped WithZero WithZeroTopology

namespace Liu.TopPlaces

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

noncomputable section

private abbrev intConj (E : Type*) [Field E] [NumberField E] [IsCMField E] : 𝓞 E ≃+* 𝓞 E :=
  (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
private abbrev fieldConj (E : Type*) [Field E] [NumberField E] [IsCMField E] : E ≃+* E :=
  (IsCMField.complexConj E).toRingEquiv

private theorem ringConj_twice (a : 𝓞 E) : (intConj E) ((intConj E) a) = a :=
  RingOfIntegers.ext (by simp only [AlgEquiv.coe_toRingEquiv,
    IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply])

private theorem conjugatePlace_pow (w : FinitePlace E) (n : ℕ) :
    (conjugatePlace w).maximalIdeal.asIdeal ^ n =
      (w.maximalIdeal.asIdeal ^ n).comap (intConj E) := by
  rw [conjugatePlace, FinitePlace.maximalIdeal_mk]
  apply (intConj E).idealComapOrderIso.symm.injective
  change Ideal.map (intConj E) ((w.maximalIdeal.asIdeal.comap (intConj E)) ^ n) =
    Ideal.map (intConj E) ((w.maximalIdeal.asIdeal ^ n).comap (intConj E))
  rw [Ideal.map_pow, Ideal.map_comap_eq_self_of_equiv (intConj E), Ideal.map_comap_eq_self_of_equiv (intConj E)]

/-- The integral valuations coincide because every prime-power membership
test is respected by conjugation. -/
theorem intValuation_conjugatePlace (w : FinitePlace E) (a : 𝓞 E) :
    (conjugatePlace w).maximalIdeal.intValuation ((intConj E) a) = w.maximalIdeal.intValuation a := by
  have hc (n : ℕ) :
      (conjugatePlace w).maximalIdeal.intValuation ((intConj E) a) ≤ WithZero.exp (-(n : ℤ)) ↔
      w.maximalIdeal.intValuation a ≤ WithZero.exp (-(n : ℤ)) := by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
      HeightOneSpectrum.intValuation_le_pow_iff_mem, conjugatePlace_pow, Ideal.mem_comap]
    exact iff_of_eq (congrArg (fun x => x ∈ w.maximalIdeal.asIdeal ^ n) (ringConj_twice a))
  by_cases ha : a = 0
  · simp [ha]
  have ha' : (intConj E) a ≠ 0 := by
    intro h
    exact ha ((intConj E).injective (h.trans (map_zero _).symm))
  apply le_antisymm
  · rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha]
    exact (hc _).2 (le_of_eq (HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha))
  · rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha']
    exact (hc _).1 (le_of_eq (HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha'))

/-- The defining valuations of the two completions agree under actual CM
conjugation on the global field. -/
theorem valuation_conjugatePlace (w : FinitePlace E) (x : E) :
    (conjugatePlace w).maximalIdeal.valuation E ((fieldConj E) x) = w.maximalIdeal.valuation E x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
  rw [map_div₀, map_div₀, map_div₀]
  change (conjugatePlace w).maximalIdeal.valuation E (algebraMap (𝓞 E) E ((intConj E) a)) /
      (conjugatePlace w).maximalIdeal.valuation E (algebraMap (𝓞 E) E ((intConj E) b)) =
        w.maximalIdeal.valuation E (algebraMap (𝓞 E) E a) /
          w.maximalIdeal.valuation E (algebraMap (𝓞 E) E b)
  simp only [HeightOneSpectrum.valuation_of_algebraMap, intValuation_conjugatePlace]

/-- Conjugation on the two dense valued copies of the original field. -/
def denseConjugate (w : FinitePlace E) :
    WithVal (w.maximalIdeal.valuation E) ≃+* WithVal ((conjugatePlace w).maximalIdeal.valuation E) :=
  WithVal.congr _ _ (fieldConj E)

private theorem denseConjugate_val (w : FinitePlace E) (x : WithVal (w.maximalIdeal.valuation E)) :
    Valued.v (denseConjugate w x) = (Valued.v x : ℤᵐ⁰) :=
  valuation_conjugatePlace w x.ofVal

private theorem denseConjugate_symm_val (w : FinitePlace E)
    (x : WithVal ((conjugatePlace w).maximalIdeal.valuation E)) :
    Valued.v ((denseConjugate w).symm x) = (Valued.v x : ℤᵐ⁰) := by
  simpa only [RingEquiv.apply_symm_apply] using
    (denseConjugate_val w ((denseConjugate w).symm x)).symm

/-- Continuity of a map of valued types preserving their full valuations,
when the source valuation is surjective. -/
private theorem continuous_of_valuation_preserving {R S Γ : Type*} [Ring R] [Ring S]
    [LinearOrderedCommGroupWithZero Γ] [Valued R Γ] [Valued S Γ]
    (f : R →+* S) (h : ∀ x : R, Valued.v (f x) = (Valued.v x : Γ))
    (hSurj : Function.Surjective (Valued.v : R → Γ)) : Continuous f := by
  apply (uniformContinuous_of_continuousAt_zero f ?_).continuous
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  let r : Γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have hr : r ≠ 0 := by
    unfold r
    exact (map_ne_zero _).2 γ.ne_zero
  obtain ⟨a, ha⟩ := hSurj r
  have ha0 : Valued.v.restrict a ≠ 0 := by
    intro hn
    apply hr
    rw [← ha, ← Valuation.embedding_restrict, hn, map_zero]
  refine ⟨Units.mk0 _ ha0, ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  change Valued.v.restrict (f x) < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding, h]
  change (Valued.v x : Γ) < r
  rwa [← ha]

theorem denseConjugate_continuous (w : FinitePlace E) : Continuous (denseConjugate w) := by
  apply continuous_of_valuation_preserving (denseConjugate w).toRingHom (denseConjugate_val w)
  exact (HeightOneSpectrum.valuation_surjective E w.maximalIdeal).comp (WithVal.equiv _).surjective

theorem denseConjugate_symm_continuous (w : FinitePlace E) : Continuous ((denseConjugate w).symm) := by
  apply continuous_of_valuation_preserving (denseConjugate w).symm.toRingHom (denseConjugate_symm_val w)
  exact (HeightOneSpectrum.valuation_surjective E (conjugatePlace w).maximalIdeal).comp
    (WithVal.equiv _).surjective

/-- The actual completed rings at conjugate finite places are identified by
the continuous extension of CM conjugation. -/
def completedConjugate (w : FinitePlace E) : CompletionAt w ≃+* CompletionAt (conjugatePlace w) :=
  (HeightOneSpectrum.adicCompletion.equiv E w.maximalIdeal).trans
    ((UniformSpace.Completion.mapRingEquiv (denseConjugate w)
      (denseConjugate_continuous w) (denseConjugate_symm_continuous w)).trans
        (HeightOneSpectrum.adicCompletion.equiv E (conjugatePlace w).maximalIdeal).symm)

theorem completedConjugate_embedding (w : FinitePlace E) (x : E) :
    completedConjugate w (FinitePlace.embedding w.maximalIdeal x) =
      FinitePlace.embedding (conjugatePlace w).maximalIdeal ((fieldConj E) x) := by
  apply (HeightOneSpectrum.adicCompletion.equiv E (conjugatePlace w).maximalIdeal).injective
  change UniformSpace.Completion.mapRingHom (denseConjugate w).toRingHom
      (denseConjugate_continuous w) (↑((WithVal.equiv (w.maximalIdeal.valuation E)).symm x)) =
    ↑((denseConjugate w).toRingHom ((WithVal.equiv (w.maximalIdeal.valuation E)).symm x))
  exact UniformSpace.Completion.mapRingHom_coe (denseConjugate_continuous w) _

theorem completedConjugate_continuous (w : FinitePlace E) :
    Continuous (completedConjugate w) := by
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion E
    (conjugatePlace w).maximalIdeal).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion E w.maximalIdeal))

/-- The ring equivalence preserves the original completed valuation on the
entire field, by equality on the dense global coefficients. -/
theorem completedConjugate_valuation (w : FinitePlace E) (x : CompletionAt w) :
    Valued.v (completedConjugate w x) = (Valued.v x : ℤᵐ⁰) := by
  have hd : DenseRange (FinitePlace.embedding w.maximalIdeal) :=
    HeightOneSpectrum.denseRange_algebraMap E w.maximalIdeal
  have hL : Continuous (Valued.v : CompletionAt (conjugatePlace w) → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective E (conjugatePlace w).maximalIdeal)
  have hR : Continuous (Valued.v : CompletionAt w → ℤᵐ⁰) :=
    Valued.continuous_valuation_of_surjective
      (HeightOneSpectrum.valuedAdicCompletion_surjective E w.maximalIdeal)
  have hdense : (fun t => Valued.v (completedConjugate w t)) ∘
      FinitePlace.embedding w.maximalIdeal = (Valued.v : CompletionAt w → ℤᵐ⁰) ∘
      FinitePlace.embedding w.maximalIdeal := by
    funext t
    change Valued.v (completedConjugate w (FinitePlace.embedding w.maximalIdeal t)) =
      Valued.v (FinitePlace.embedding w.maximalIdeal t)
    rw [completedConjugate_embedding]
    simp only [FinitePlace.embedding_apply,
      HeightOneSpectrum.adicCompletion.valued_coe]
    exact valuation_conjugatePlace w t
  exact congrFun (hd.equalizer (hL.comp (completedConjugate_continuous w)) hR hdense) x

/-- A split pair uses the original local integer cell on both components. -/
theorem completedConjugate_mem_integers (w : FinitePlace E) (x : CompletionAt w) :
    completedConjugate w x ∈ CompletionIntegers (conjugatePlace w) ↔
      x ∈ CompletionIntegers w := by
  change Valued.v (completedConjugate w x) ≤ (1 : ℤᵐ⁰) ↔ Valued.v x ≤ (1 : ℤᵐ⁰)
  rw [completedConjugate_valuation]

/-- The same equivalence restricts to the original local integer rings. -/
def completedConjugate_integerEquiv (w : FinitePlace E) :
    (CompletionIntegers w) ≃+* (CompletionIntegers (conjugatePlace w)) where
  toFun x := ⟨completedConjugate w x.val, (completedConjugate_mem_integers w x.val).2 x.property⟩
  invFun y := ⟨(completedConjugate w).symm y.val, (completedConjugate_mem_integers w _).1 <| by
    rw [RingEquiv.apply_symm_apply]; exact y.property⟩
  left_inv x := Subtype.ext ((completedConjugate w).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((completedConjugate w).apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul (completedConjugate w) x.val y.val)
  map_add' x y := Subtype.ext (map_add (completedConjugate w) x.val y.val)

section Pair

variable (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)
  (w : Selected S)

abbrev pairFirst : PlacesInOrbit S stable (orbitOf S stable w) := ⟨w, rfl⟩

def pairSecond : PlacesInOrbit S stable (orbitOf S stable w) :=
  ⟨selectedConj S stable w, Quotient.sound (Or.inr (selectedConj_apply_apply S stable w).symm)⟩

/-- The two components of a nonfixed orbit are the actual place and its
conjugate. -/
def actualPairIndex (h : conjugatePlace w.val ≠ w.val) :
    Bool ≃ PlacesInOrbit S stable (orbitOf S stable w) := by
  classical
  have hneq : pairSecond S stable w ≠ pairFirst S stable w :=
    fun he => h (congrArg (fun x => x.val.val) he)
  refine
    { toFun := fun b => if b then pairSecond S stable w else pairFirst S stable w
      invFun := fun a => decide (a ≠ pairFirst S stable w)
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    cases b <;> simp [hneq]
  · intro a
    rcases (same_placeOrbit_iff S stable w a.val).1 a.property.symm with hw | hcw
    · have ha : a = pairFirst S stable w := Subtype.ext hw
      rw [ha]
      simp
    · have ha : a = pairSecond S stable w := Subtype.ext (Subtype.ext hcw)
      rw [ha]
      simp [hneq]

/-- Identify the actual split orbit with a pair of copies of the completion
at the first place. The second factor uses completed CM conjugation. -/
def splitCompletionPair (h : conjugatePlace w.val ≠ w.val) :
    (∀ a : PlacesInOrbit S stable (orbitOf S stable w), CompletionAt a.val.val) ≃+*
      CompletionAt w.val × CompletionAt w.val := by
  let e := actualPairIndex S stable w h
  let R (b : Bool) := CompletionAt (e b).val.val
  let f (b : Bool) : R b ≃+* CompletionAt w.val := by
    cases b
    · exact RingEquiv.refl _
    · exact (completedConjugate w.val).symm
  let p : (Bool → CompletionAt w.val) ≃+* CompletionAt w.val × CompletionAt w.val :=
    { toEquiv := Equiv.boolArrowEquivProd _
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact (RingEquiv.piCongrLeft' (fun a => CompletionAt a.val.val) e.symm).trans
    ((RingEquiv.piCongrRight f).trans p)

theorem splitCompletionPair_apply (h : conjugatePlace w.val ≠ w.val)
    (x : ∀ a : PlacesInOrbit S stable (orbitOf S stable w), CompletionAt a.val.val) :
    splitCompletionPair S stable w h x =
      (x (pairFirst S stable w), (completedConjugate w.val).symm (x (pairSecond S stable w))) :=
  rfl

/-- Integrality in the original two complete local fields is exactly
componentwise integrality in the split model. -/
theorem splitCompletionPair_mem_integers (h : conjugatePlace w.val ≠ w.val)
    (x : ∀ a : PlacesInOrbit S stable (orbitOf S stable w), CompletionAt a.val.val) :
    ((splitCompletionPair S stable w h x).1 ∈ CompletionIntegers w.val ∧
      (splitCompletionPair S stable w h x).2 ∈ CompletionIntegers w.val) ↔
        ∀ a, x a ∈ CompletionIntegers a.val.val := by
  rw [splitCompletionPair_apply]
  let y : CompletionAt (conjugatePlace w.val) := x (pairSecond S stable w)
  have hI : (completedConjugate w.val).symm y ∈ CompletionIntegers w.val ↔
      y ∈ CompletionIntegers (conjugatePlace w.val) := by
    simpa only [RingEquiv.apply_symm_apply] using
      (completedConjugate_mem_integers w.val ((completedConjugate w.val).symm y)).symm
  constructor
  · intro hx a
    obtain ⟨b, hb⟩ := (actualPairIndex S stable w h).surjective a
    rw [← hb]
    cases b
    · exact hx.1
    · exact hI.1 hx.2
  · intro hx
    exact ⟨hx (pairFirst S stable w), hI.2 (hx (pairSecond S stable w))⟩

end Pair

end

#print axioms intValuation_conjugatePlace
#print axioms valuation_conjugatePlace
#print axioms denseConjugate_continuous
#print axioms completedConjugate
#print axioms completedConjugate_embedding
#print axioms completedConjugate_valuation
#print axioms completedConjugate_mem_integers
#print axioms completedConjugate_integerEquiv
#print axioms splitCompletionPair_apply
#print axioms splitCompletionPair_mem_integers

end Liu.TopPlaces

