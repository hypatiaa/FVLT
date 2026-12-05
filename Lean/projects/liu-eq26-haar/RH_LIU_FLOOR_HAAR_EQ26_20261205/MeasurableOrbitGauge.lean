import OrbitFloorHaar

/-! Measurable sections of the actual inverse orbit map from the continuous local sections. -/

open MeasureTheory Set Filter Function
open scoped Topology

namespace Liu.FloorHaar

/-- Patch local continuous sections over a countable subcover, using the first chart
at each point. The resulting Borel section need not be continuous. -/
theorem measurable_section_of_local_sections {G Y : Type*} [Nonempty G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (q : G → Y)
    (hlocal : ∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ s : Y → G,
      ContinuousOn s U ∧ ∀ x ∈ U, q (s x) = x) :
    ∃ s : Y → G, Measurable s ∧ ∀ y, q (s y) = y := by
  classical
  by_cases hY : Nonempty Y
  · have := hY
    choose U s hopen hcontains hcont hright using (show ∀ y, ∃ (U : Set Y) (s : Y → G),
      IsOpen U ∧ y ∈ U ∧ ContinuousOn s U ∧ ∀ x ∈ U, q (s x) = x from by
        intro y
        obtain ⟨U, hU, hUy, s, hs, hr⟩ := hlocal y
        exact ⟨U, s, hU, hUy, hs, hr⟩)
    have hcover : (Set.univ : Set Y) ⊆ ⋃ y, U y := fun y _ => mem_iUnion.mpr ⟨y, hcontains y⟩
    obtain ⟨f, hf⟩ := isLindelof_univ.indexed_countable_subcover U hopen hcover
    have hhit (y : Y) : ∃ n : ℕ, y ∈ U (f n) := mem_iUnion.mp (hf (show y ∈ Set.univ from trivial))
    let (n : ℕ) : DecidablePred (U (f n)) := fun y => Classical.propDecidable (y ∈ U (f n))
    let s' (n : ℕ) (y : Y) := if hy : y ∈ U (f n) then s (f n) y else Classical.choice ‹Nonempty G›
    have hmeas (n : ℕ) : Measurable (s' n) := by
      unfold s'
      exact ((continuousOn_iff_continuous_domRestrict.mp (hcont (f n))).measurable).dite
        measurable_const ((hopen (f n)).measurableSet)
    refine ⟨fun y => s' (Nat.find (hhit y)) y,
      Measurable.find hmeas (fun n => (hopen (f n)).measurableSet) hhit, ?_⟩
    intro y
    have hy := Nat.find_spec (hhit y)
    change q (s' (Nat.find (hhit y)) y) = y
    simpa [s', hy] using hright _ _ hy
  · exact ⟨fun _ => Classical.choice ‹Nonempty G›, measurable_const,
      fun y => (hY ⟨y⟩).elim⟩

section Action

variable {G X Y : Type*} [Group G] [MulAction G X]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace Y]

omit [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The fibre of `g ↦ g⁻¹ • z` is a left coset of the actual stabilizer of `z`. -/
theorem inverse_action_same_fibre (z : X) (g k : G) :
    g⁻¹ • z = k⁻¹ • z ↔ g * k⁻¹ ∈ MulAction.stabilizer G z := by
  change g⁻¹ • z = k⁻¹ • z ↔ (g * k⁻¹) • z = z
  constructor
  · intro h
    rw [mul_smul, ← h, smul_inv_smul]
  · intro h
    rw [mul_smul] at h
    have hh := congrArg (fun x : X => g⁻¹ • x) h
    exact (by simpa using hh.symm)

/-- Identify the abstract floor chart with the inverse orbit in a realization of the
norm quadric. The group-theoretic same-fibre criterion is proved from the action. -/
noncomputable def orbitSection_of_inverse_action (z : X) (q : G → Y) (coord : Y → X)
    (hcoord : Injective coord) (hq : ∀ g, coord (q g) = g⁻¹ • z)
    (hqm : Measurable q) (σ : Y → G) (hσ : Measurable σ) (hqs : ∀ y, q (σ y) = y) :
    OrbitSection (MulAction.stabilizer G z) Y where
  orbit := q
  lift := σ
  orbit_measurable := hqm
  lift_measurable := hσ
  right_inverse := hqs
  same_fibre g k := by
    rw [← inverse_action_same_fibre, ← hq, ← hq]
    exact hcoord.eq_iff.symm

end Action

#print axioms measurable_section_of_local_sections
#print axioms inverse_action_same_fibre
#print axioms orbitSection_of_inverse_action

end Liu.FloorHaar
