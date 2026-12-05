import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Liu §13.2 chooses a single finite place set for the Bessel data. Construct
it by taking all required nonunit supports and closing under CM conjugation.
The orbit index here is on the actual finite places of the given CM field. -/

open NumberField IsDedekindDomain

namespace Liu.TopPlaces

variable {E : Type*} [Field E] [NumberField E]

noncomputable section

/-- A nonzero coefficient contributes just its nonunit places. A zero matrix
entry has no denominator and does not enter the list. -/
def nonunitPlaces (a : E) : Finset (FinitePlace E) := by
  classical
  exact if ha : a = 0 then ∅ else (FinitePlace.hasFiniteMulSupport ha).toFinset

@[simp]
theorem mem_nonunitPlaces (a : E) (w : FinitePlace E) :
    w ∈ nonunitPlaces a ↔ a ≠ 0 ∧ w a ≠ 1 := by
  classical
  by_cases ha : a = 0 <;> simp [nonunitPlaces, ha, Function.mulSupport]

/-- For a nonzero integral level scalar this is exactly the set of finite
places above its prime divisors. -/
theorem mem_nonunitPlaces_natCast_iff (n : ℕ) (hn : n ≠ 0) (w : FinitePlace E) :
    w ∈ nonunitPlaces (n : E) ↔ (n : 𝓞 E) ∈ w.maximalIdeal.asIdeal := by
  rw [mem_nonunitPlaces, and_iff_right (Nat.cast_ne_zero.mpr hn)]
  change w ((n : 𝓞 E) : E) ≠ 1 ↔ _
  rw [← FinitePlace.norm_embedding_eq]
  change ‖FinitePlace.embedding w.maximalIdeal (algebraMap (𝓞 E) E (n : 𝓞 E))‖ ≠ 1 ↔ _
  exact (FinitePlace.norm_eq_one_iff_notMem E w.maximalIdeal (n : 𝓞 E)).not.trans not_not

variable [IsCMField E]

/-- Pull back prime ideals along the actual complex conjugation on the ring
of integers of the supplied CM field. -/
def conjugatePlace (w : FinitePlace E) : FinitePlace E :=
  let c := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  FinitePlace.mk (HeightOneSpectrum.comap c c.surjective w.maximalIdeal)

@[simp]
theorem conjugatePlace_involution (w : FinitePlace E) :
    conjugatePlace (conjugatePlace w) = w := by
  apply FinitePlace.maximalIdeal_injective
  simp only [conjugatePlace, FinitePlace.maximalIdeal_mk]
  apply HeightOneSpectrum.ext
  apply Ideal.ext
  intro x
  change IsCMField.ringOfIntegersComplexConj E (IsCMField.ringOfIntegersComplexConj E x)
    ∈ w.maximalIdeal.asIdeal ↔ x ∈ w.maximalIdeal.asIdeal
  have hx : IsCMField.ringOfIntegersComplexConj E
      (IsCMField.ringOfIntegersComplexConj E x) = x :=
    RingOfIntegers.ext (by simp only [IsCMField.coe_ringOfIntegersComplexConj,
      IsCMField.complexConj_apply_apply])
  rw [hx]

def conjugateEquiv : FinitePlace E ≃ FinitePlace E where
  toFun := conjugatePlace
  invFun := conjugatePlace
  left_inv := conjugatePlace_involution
  right_inv := conjugatePlace_involution

/-- Collect the finite coefficient records used in §13.2. -/
def placeCoefficients (basis inverseBasis ratios classReps inverseClassReps : Finset E) :
    Finset E := by
  classical
  exact basis ∪ inverseBasis ∪ ratios ∪ classReps ∪ inverseClassReps

/-- The required places for Liu's finite integrals. The lists are read in the
original rational coefficient field. Extra places allow the finite enlargement
used in the paper. -/
def requiredPlaces (M N : ℕ) (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) : Finset (FinitePlace E) := by
  classical
  exact nonunitPlaces (M : E) ∪ nonunitPlaces (N : E) ∪
    (placeCoefficients basis inverseBasis ratios classReps inverseClassReps).biUnion
      nonunitPlaces ∪ extra

def conjugationClosure (S : Finset (FinitePlace E)) : Finset (FinitePlace E) := by
  classical
  exact S ∪ S.map conjugateEquiv.toEmbedding

@[simp]
theorem mem_conjugationClosure (S : Finset (FinitePlace E)) (w : FinitePlace E) :
    w ∈ conjugationClosure S ↔ w ∈ S ∨ conjugatePlace w ∈ S := by
  classical
  rw [conjugationClosure, Finset.mem_union]
  apply or_congr Iff.rfl
  rw [Finset.mem_map]
  constructor
  · rintro ⟨v, hv, he⟩
    have hh : conjugatePlace v = w := he
    rwa [← hh, conjugatePlace_involution]
  · intro h
    exact ⟨conjugatePlace w, h, conjugatePlace_involution w⟩

/-- A single conjugation-stable choice that works for every coefficient in the
supplied finite data. No choice of embeddings within a split pair is made. -/
def chosenPlaces (M N : ℕ) (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) : Finset (FinitePlace E) :=
  conjugationClosure (requiredPlaces M N basis inverseBasis ratios classReps inverseClassReps extra)

theorem required_subset_chosenPlaces (M N : ℕ)
    (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) :
    requiredPlaces M N basis inverseBasis ratios classReps inverseClassReps extra ⊆
      chosenPlaces M N basis inverseBasis ratios classReps inverseClassReps extra := by
  intro w hw
  exact (mem_conjugationClosure _ _).2 (Or.inl hw)

theorem conjugationClosure_stable (S : Finset (FinitePlace E)) (w : FinitePlace E) :
    conjugatePlace w ∈ conjugationClosure S ↔ w ∈ conjugationClosure S := by
  simp only [mem_conjugationClosure, conjugatePlace_involution]
  exact or_comm

/-- Outside the selected set the level scalars and every nonzero supplied
coefficient are units for the finite-place absolute value. -/
theorem unit_outside_chosenPlaces (M N : ℕ) (hM : M ≠ 0) (hN : N ≠ 0)
    (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) (w : FinitePlace E)
    (hw : w ∉ chosenPlaces M N basis inverseBasis ratios classReps inverseClassReps extra) :
    w (M : E) = 1 ∧ w (N : E) = 1 ∧
      ∀ a ∈ placeCoefficients basis inverseBasis ratios classReps inverseClassReps,
        a ≠ 0 → w a = 1 := by
  classical
  have hnot := mt (fun h => required_subset_chosenPlaces M N basis inverseBasis ratios
    classReps inverseClassReps extra h) hw
  have hMn : (M : E) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have hNn : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [requiredPlaces, Finset.mem_union, Finset.mem_biUnion, mem_nonunitPlaces,
    not_or] at hnot
  exact ⟨not_not.mp (fun hm => hnot.1.1.1 ⟨hMn, hm⟩),
    not_not.mp (fun hn => hnot.1.1.2 ⟨hNn, hn⟩),
    fun a ha ha0 => not_not.mp (fun hwa => hnot.1.2 ⟨a, ha, ha0, hwa⟩)⟩

/-- The places in a chosen finite conjugation-stable set. -/
abbrev Selected (S : Finset (FinitePlace E)) := {w : FinitePlace E // w ∈ S}

def selectedConj (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) (w : Selected S) : Selected S :=
  ⟨conjugatePlace w.val, stable w.val w.property⟩

@[simp]
theorem selectedConj_apply_apply (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) (w : Selected S) :
    selectedConj S stable (selectedConj S stable w) = w :=
  Subtype.ext (conjugatePlace_involution w.val)

def conjugationSetoid (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) : Setoid (Selected S) where
  r w v := v = w ∨ v = selectedConj S stable w
  iseqv := by
    constructor
    · intro w
      exact Or.inl rfl
    · intro w v h
      rcases h with h | h
      · exact Or.inl h.symm
      · right
        rw [h, selectedConj_apply_apply]
    · intro w v u h₁ h₂
      rcases h₁ with h₁ | h₁
      · subst v
        exact h₂
      · rcases h₂ with h₂ | h₂
        · exact Or.inr (h₂.trans h₁)
        · left
          rw [h₂, h₁, selectedConj_apply_apply]

/-- The index for the semilocal product has one term for each conjugation
orbit of actual selected places. -/
abbrev PlaceOrbit (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) := Quotient (conjugationSetoid S stable)

noncomputable instance (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) : Fintype (PlaceOrbit S stable) := by
  classical
  exact Fintype.ofFinite _

theorem same_placeOrbit_iff (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) (w v : Selected S) :
    (Quotient.mk (conjugationSetoid S stable) w : PlaceOrbit S stable) = Quotient.mk _ v ↔
      v = w ∨ v.val = conjugatePlace w.val := by
  constructor
  · intro h
    rcases Quotient.exact h with h | h
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val h)
  · intro h
    apply Quotient.sound
    exact h.elim Or.inl (fun hv => Or.inr (Subtype.ext hv))

/-- A fixed place gives a singleton orbit, and a nonfixed place gives the
two distinct places in a split pair. The extension being unramified is a
separate arithmetic input about the local completion over the fixed field. -/
theorem placeOrbit_cases (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) (w : Selected S) :
    (conjugatePlace w.val = w.val ∧
      ∀ v : Selected S, Quotient.mk (conjugationSetoid S stable) w = Quotient.mk _ v ↔ v = w)
    ∨ (conjugatePlace w.val ≠ w.val ∧
      ∀ v : Selected S, Quotient.mk (conjugationSetoid S stable) w = Quotient.mk _ v ↔
        v = w ∨ v.val = conjugatePlace w.val) := by
  by_cases h : conjugatePlace w.val = w.val
  · refine Or.inl ⟨h, ?_⟩
    intro v
    rw [same_placeOrbit_iff, h]
    exact or_iff_left_of_imp Subtype.ext
  · exact Or.inr ⟨h, same_placeOrbit_iff S stable w⟩

/-- The specific place-orbit index used for the finite Bessel data. -/
abbrev ChosenOrbit (M N : ℕ) (basis inverseBasis ratios classReps inverseClassReps : Finset E)
    (extra : Finset (FinitePlace E)) :=
  PlaceOrbit (chosenPlaces M N basis inverseBasis ratios classReps inverseClassReps extra)
    (fun w hw => (conjugationClosure_stable _ w).2 hw)

/-- Distinctness from the conjugate is independent of the representative. -/
theorem splitPair_iff_of_same_orbit (S : Finset (FinitePlace E))
    (stable : ∀ w ∈ S, conjugatePlace w ∈ S) (w v : Selected S)
    (h : Quotient.mk (conjugationSetoid S stable) w = Quotient.mk _ v) :
    conjugatePlace v.val ≠ v.val ↔ conjugatePlace w.val ≠ w.val := by
  rcases (same_placeOrbit_iff S stable w v).1 h with h | h
  · rw [h]
  · rw [h, conjugatePlace_involution, ne_comm]

end

/-- The top norm is nonzero after passage to any local field of characteristic zero. -/
theorem terminalNorm_ne_zero {L : Type*} [Field L] [CharZero L] {N : ℕ}
    (hN : N ≠ 0) : -(N : L) ≠ 0 :=
  neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)

/-- In particular the top norm remains nonzero at the actual completion
attached to each of Liu's places. -/
theorem terminalNorm_completion_ne_zero
    (w : FinitePlace E) {N : ℕ} (hN : N ≠ 0) :
    FinitePlace.embedding w.maximalIdeal (-(N : E)) ≠ 0 := by
  exact (map_ne_zero _).2 (terminalNorm_ne_zero hN)

noncomputable section

variable [IsCMField E]

/-- The field completed at the actual finite place. -/
abbrev CompletionAt (w : FinitePlace E) :=
  w.maximalIdeal.adicCompletion E

/-- The corresponding integer ring from the valuation of the completion. -/
abbrev CompletionIntegers (w : FinitePlace E) :=
  w.maximalIdeal.adicCompletionIntegers E

variable (S : Finset (FinitePlace E)) (stable : ∀ w ∈ S, conjugatePlace w ∈ S)

def orbitOf (w : Selected S) : PlaceOrbit S stable :=
  Quotient.mk (conjugationSetoid S stable) w

abbrev PlacesInOrbit (o : PlaceOrbit S stable) := {w : Selected S // orbitOf S stable w = o}

/-- Regroup the actual completion factors by conjugation orbit. At a pair
the two completed fields are still tracked individually. -/
def completionFactors :
    (∀ w : Selected S, CompletionAt w.val) ≃+*
      (∀ o : PlaceOrbit S stable, ∀ w : PlacesInOrbit S stable o, CompletionAt w.val.val) where
  toFun u := fun _ w => u w.val
  invFun u := fun w => u (orbitOf S stable w) ⟨w, rfl⟩
  left_inv u := rfl
  right_inv u := by
    funext o w
    rcases w with ⟨w, hw⟩
    cases hw
    rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The placewise terminal norm is the same nonzero element of the global
field embedded into each actual local completion. -/
theorem terminalNorm_orbit_ne_zero (o : PlaceOrbit S stable) {N : ℕ} (hN : N ≠ 0) :
    (fun w : PlacesInOrbit S stable o => FinitePlace.embedding w.val.val.maximalIdeal (-(N : E)))
      ≠ 0 := by
  refine Quotient.inductionOn o ?_
  intro w hzero
  exact terminalNorm_completion_ne_zero w.val hN
    (congrFun hzero (⟨w, rfl⟩ : PlacesInOrbit S stable (orbitOf S stable w)))

end

#print axioms chosenPlaces
#print axioms unit_outside_chosenPlaces
#print axioms placeOrbit_cases
#print axioms terminalNorm_completion_ne_zero
#print axioms completionFactors
#print axioms terminalNorm_orbit_ne_zero

end Liu.TopPlaces
