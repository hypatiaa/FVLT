import MeasurableOrbitGauge
import SplitOrbitSection

/-! Borel sections for the marked inverse Hermitian orbit at the split finite factors. -/

open Set MeasureTheory LiuOrbitalSection

namespace Liu.FloorHaar

variable {F R V : Type*} [Field F] [CharZero F] [CommRing R] [StarRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R] [ContinuousStar R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V] [SecondCountableTopology V]

/-- Patch the source's continuous rational split sections to obtain a Borel section of
the marked orbit map. The split phase lemma supplies a lift for every target vector. -/
theorem measurable_inverseOrbit_split_section (ξ : R ≃+* F × F)
    (hξ : ∀ r : R, ξ (star r) = (ξ r).swap)
    (h : HermitianForm R V) (hh : Continuous fun p : V × V => h p.1 p.2) (hs : h.IsSymm)
    (q : Rˣ) (z : V) (hz : h z z = (q : R))
    [MeasurableSpace (HermitianLift h)] [BorelSpace (HermitianLift h)]
    [MeasurableSpace (normQuadric h (q : R))] [BorelSpace (normQuadric h (q : R))] :
    ∃ s : normQuadric h (q : R) → HermitianLift h,
      Measurable s ∧ ∀ a, inverseOrbit z hz (s a) = a := by
  classical
  have : Nonempty (HermitianLift h) := ⟨⟨LinearEquiv.refl R V, fun _ _ => rfl⟩⟩
  have h2 : IsUnit (2 : R) := by
    have heq : ξ (2 : R) = (2, 2) := by
      change ξ ((2 : ℕ) : R) = (2,2)
      rw [map_natCast]
      rfl
    have hu : IsUnit (ξ (2 : R)) := by
      rw [heq, Prod.isUnit_iff]
      exact ⟨isUnit_iff_ne_zero.mpr two_ne_zero, isUnit_iff_ne_zero.mpr two_ne_zero⟩
    have hi := hu.map ξ.symm.toMonoidHom
    change IsUnit (ξ.symm (ξ (2 : R))) at hi
    rwa [ξ.symm_apply_apply] at hi
  apply measurable_section_of_local_sections (inverseOrbit z hz)
  intro a
  obtain ⟨phase, hp, hcoef⟩ := exists_split_unit_phase ξ hξ q (h z (a : V))
  have hpair : h (z+(phase : R) • (a : V)) ((phase : R) • (a : V)) =
      (q : R) + (phase : R) * h z (a : V) := by
    have ha : h (a : V) a = (q : R) := a.property
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
      LinearMap.smul_apply, smul_eq_mul, map_smul, ha]
    linear_combination ((q : R)) * hp
  obtain ⟨g, hgz, hgc⟩ := exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property phase hp
    (hpair.symm ▸ hcoef)
  obtain ⟨U, hU, haU, σ, hσ, hr⟩ := exists_local_rational_orbit_section h hs hh q h2 z hz a g hgz hgc
  let lift (x : normQuadric h (q : R)) : HermitianLift h := if hx : x ∈ U then σ ⟨x,hx⟩ else g
  refine ⟨U, hU, haU, lift, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have he : U.domRestrict lift = σ := by
      funext x
      simp [lift, x.property]
    rwa [he]
  · intro x hx
    simpa [lift, hx] using hr ⟨x,hx⟩

#print axioms measurable_inverseOrbit_split_section

end Liu.FloorHaar
