import MarkedSplitOrbitGauge
import ContinuousOrbitSection

/-! Patch the actual rational nonsplit sections to a measurable inverse-orbit
section at nonzero norm, for use by the top-orbit measure construction. -/

open Set MeasureTheory LiuOrbitalSection

namespace Liu.FloorHaar

variable {F V : Type*} [Field F] [StarRing F] [CharZero F]
  [TopologicalSpace F] [IsTopologicalRing F] [IsOpenUnits F] [ContinuousStar F]
  [AddCommGroup V] [Module F V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul F V] [SecondCountableTopology V]

/-- Over a nonsplit field the two phases 1 and -1 give a live rational chart
at each point. Their measurable patch provides the section rather than adding
it as an assumption. -/
theorem measurable_inverseOrbit_field_section (h : HermitianForm F V)
    (hh : Continuous fun p : V × V => h p.1 p.2) (hs : h.IsSymm)
    (q : Fˣ) (z : V) (hz : h z z = (q : F))
    [MeasurableSpace (HermitianLift h)] [BorelSpace (HermitianLift h)]
    [MeasurableSpace (normQuadric h (q : F))] [BorelSpace (normQuadric h (q : F))] :
    ∃ s : normQuadric h (q : F) → HermitianLift h,
      Measurable s ∧ ∀ a, inverseOrbit z hz (s a) = a := by
  classical
  have : Nonempty (HermitianLift h) := ⟨⟨LinearEquiv.refl F V, fun _ _ => rfl⟩⟩
  apply measurable_section_of_local_sections (inverseOrbit z hz)
  intro a
  have hl : ∃ g : HermitianLift h, g.1 a = z ∧ Continuous (g.1 : V → V) := by
    by_cases hc : h (z+(a : V)) (a : V) = 0
    · have hc' : h (z + - (a : V)) (- (a : V)) = 2 * (q : F) := by
        have ha : h (a : V) a = (q : F) := a.property
        simp only [map_add, LinearMap.add_apply, ha] at hc
        simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, ha]
        linear_combination -hc
      apply exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property (-1) (by simp)
      have hscl : (↑(-1 : Fˣ) : F) • (a : V) = -(a : V) := by simp
      rw [hscl, hc']
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero (Units.ne_zero q))
    · apply exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property 1 (by simp)
      simpa using (isUnit_iff_ne_zero.mpr hc)
  obtain ⟨g, hgz, hgc⟩ := hl
  obtain ⟨U, hU, haU, σ, hσ, hr⟩ := exists_local_rational_orbit_section h hs hh q
    (isUnit_iff_ne_zero.mpr two_ne_zero) z hz a g hgz hgc
  let lift (x : normQuadric h (q : F)) : HermitianLift h := if hx : x ∈ U then σ ⟨x,hx⟩ else g
  refine ⟨U, hU, haU, lift, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have he : U.domRestrict lift = σ := by funext x; simp [lift, x.property]
    rwa [he]
  · intro x hx
    simpa [lift, hx] using hr ⟨x,hx⟩

#print axioms measurable_inverseOrbit_field_section

end Liu.FloorHaar
