import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.Valued.LocallyCompact

/-! The actual valuation integer ring of a finite number-field completion is
compact. The residue comparison uses dense approximation in the original
number field and approximation of integral field elements by global integers. -/

open Function Set NumberField IsDedekindDomain HeightOneSpectrum
open scoped NumberField WithZero Valued

namespace Liu.FixedCompletion

variable {E : Type*} [Field E] [NumberField E]

abbrev PlaceField (w : FinitePlace E) := w.maximalIdeal.adicCompletion E

noncomputable abbrev PlaceIntegers (w : FinitePlace E) := w.maximalIdeal.adicCompletionIntegers E

private theorem placeInteger_mem_maximalIdeal_iff (w : FinitePlace E) (x : PlaceIntegers w) :
    x ∈ IsLocalRing.maximalIdeal (PlaceIntegers w) ↔
      (Valued.v : Valuation (PlaceField w) ℤᵐ⁰) (x : PlaceField w) < 1 := by
  exact Valuation.mem_maximalIdeal_iff (K := PlaceField w)
    (v := (Valued.v : Valuation (PlaceField w) ℤᵐ⁰))
    (a := (show (Valued.v : Valuation (PlaceField w) ℤᵐ⁰).valuationSubring from x))

/-- The actual global-to-local map followed by reduction. -/
noncomputable def residueFromIntegers (w : FinitePlace E) :
    𝓞 E →+* IsLocalRing.ResidueField (PlaceIntegers w) :=
  (IsLocalRing.residue (PlaceIntegers w)).comp (algebraMap (𝓞 E) (PlaceIntegers w))

/-- The kernel is the finite place ideal, with no change of normalization. -/
theorem residueFromIntegers_eq_zero_iff (w : FinitePlace E) (a : 𝓞 E) :
    residueFromIntegers w a = 0 ↔ a ∈ w.maximalIdeal.asIdeal := by
  change IsLocalRing.residue (PlaceIntegers w) (algebraMap _ _ a) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff]
  rw [placeInteger_mem_maximalIdeal_iff]
  rw [algebraMap_adicCompletionIntegers_apply, valuedAdicCompletion_eq_valuation',
    valuation_lt_one_iff_mem]

/-- Every residue class already has a representative in the original ring
of integers. The two approximation steps keep the error strictly below one. -/
theorem residueFromIntegers_surjective (w : FinitePlace E) :
    Surjective (residueFromIntegers w) := by
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  let v : Valuation (PlaceField w) ℤᵐ⁰ := Valued.v
  have hx : v (x : PlaceField w) ≤ 1 := x.property
  obtain ⟨b, hb⟩ :=
    (w.maximalIdeal.denseRange_algebraMap (K := E)).exists_mem_open
      (Metric.isOpen_ball (x := (x : PlaceField w)) (ε := (1 : ℝ)))
      ⟨(x : PlaceField w), Metric.mem_ball_self zero_lt_one⟩
  have hb₁ : v (algebraMap E (PlaceField w) b - (x : PlaceField w)) < 1 :=
    Valued.toNormedField.norm_lt_one_iff.mp (by simpa only [Metric.mem_ball, dist_eq_norm] using hb)
  have hb₂ : w.maximalIdeal.valuation E b ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    change v (algebraMap E (PlaceField w) b) ≤ 1
    calc
      _ = v ((algebraMap E (PlaceField w) b - (x : PlaceField w)) + (x : PlaceField w)) := by
        rw [sub_add_cancel]
      _ ≤ _ := (v.map_add _ _).trans (max_le hb₁.le hx)
  obtain ⟨a, ha⟩ := w.maximalIdeal.exists_valuation_sub_lt_of_integer hb₂ (1 : (ℤᵐ⁰)ˣ)
  refine ⟨a, ?_⟩
  change IsLocalRing.residue (PlaceIntegers w) (algebraMap (𝓞 E) (PlaceIntegers w) a) =
    IsLocalRing.residue (PlaceIntegers w) x
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  rw [placeInteger_mem_maximalIdeal_iff]
  change v ((algebraMap (𝓞 E) (PlaceIntegers w) a : PlaceField w) - (x : PlaceField w)) < 1
  rw [algebraMap_adicCompletionIntegers_apply]
  have ha₁ : v (algebraMap E (PlaceField w) (algebraMap (𝓞 E) E a) -
      algebraMap E (PlaceField w) b) < 1 := by
    rw [← map_sub]
    change Valued.v ((algebraMap (𝓞 E) E a - b : E) : PlaceField w) < 1
    rw [valuedAdicCompletion_eq_valuation']
    exact ha
  change v (algebraMap E (PlaceField w) (algebraMap (𝓞 E) E a) - (x : PlaceField w)) < 1
  rw [← sub_add_sub_cancel _ (algebraMap E (PlaceField w) b)]
  exact (v.map_add _ _).trans_lt (max_lt ha₁ hb₁)

/-- The original residue field and the completed residue field are isomorphic. -/
noncomputable def placeResidueEquiv (w : FinitePlace E) :
    (𝓞 E ⧸ w.maximalIdeal.asIdeal) ≃+* IsLocalRing.ResidueField (PlaceIntegers w) := by
  let f := Ideal.Quotient.lift w.maximalIdeal.asIdeal (residueFromIntegers w)
    (fun a ha => (residueFromIntegers_eq_zero_iff w a).2 ha)
  have hf : Surjective f :=
    Ideal.Quotient.lift_surjective_of_surjective w.maximalIdeal.asIdeal _
      (residueFromIntegers_surjective w)
  refine RingEquiv.ofBijective f ⟨?_, hf⟩
  intro u v huv
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
  apply Ideal.Quotient.eq.mpr
  apply (residueFromIntegers_eq_zero_iff w (a - b)).1
  rw [map_sub, sub_eq_zero]
  exact huv

@[simp] theorem placeResidueEquiv_mk (w : FinitePlace E) (a : 𝓞 E) :
    placeResidueEquiv w (Ideal.Quotient.mk w.maximalIdeal.asIdeal a) =
      residueFromIntegers w a := rfl

/-- Compactness for the actual valuation-subring subtype and topology. -/
theorem isCompact_placeIntegers (w : FinitePlace E) :
    IsCompact (PlaceIntegers w : Set (PlaceField w)) := by
  let _ : Finite (𝓞 E ⧸ w.maximalIdeal.asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient w.maximalIdeal.ne_bot
  have hfinite : Finite (IsLocalRing.ResidueField (PlaceIntegers w)) :=
    Finite.of_equiv _ (placeResidueEquiv w).toEquiv
  have hclosed : IsClosed (PlaceIntegers w : Set (PlaceField w)) := by
    change IsClosed {x : PlaceField w | x ∈ (Valued.v : Valuation _ ℤᵐ⁰).integer}
    rw [Valued.toNormedField.setOfPred_mem_integer_eq_closedBall]
    exact Metric.isClosed_closedBall
  have hcomplete : CompleteSpace (PlaceIntegers w) := hclosed.completeSpace_coe
  refine isCompact_iff_compactSpace.mpr ?_
  apply (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
    (K := PlaceField w) (Γ₀ := ℤᵐ⁰)).2
  change CompleteSpace (PlaceIntegers w) ∧ IsDiscreteValuationRing (PlaceIntegers w) ∧
    Finite (IsLocalRing.ResidueField (PlaceIntegers w))
  exact ⟨hcomplete, inferInstance, hfinite⟩

/-- These completions are proper for the canonical finite-place norm. -/
theorem properSpace_placeField (w : FinitePlace E) : ProperSpace (PlaceField w) := by
  apply (Valued.integer.properSpace_iff_compactSpace_integer
    (K := PlaceField w) (Γ₀ := ℤᵐ⁰)).2
  change CompactSpace (PlaceIntegers w)
  exact isCompact_iff_compactSpace.mp (isCompact_placeIntegers w)

/-- The dense copy of the original number field is countable. -/
theorem secondCountable_placeField (w : FinitePlace E) : SecondCountableTopology (PlaceField w) := by
  let _ : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.toEquiv.symm
  let _ := (HeightOneSpectrum.denseRange_algebraMap E w.maximalIdeal).separableSpace'
  exact UniformSpace.secondCountable_of_separable _

#print axioms residueFromIntegers_surjective
#print axioms placeResidueEquiv
#print axioms isCompact_placeIntegers
#print axioms properSpace_placeField
#print axioms secondCountable_placeField

end Liu.FixedCompletion
