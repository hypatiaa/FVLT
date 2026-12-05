import Mathlib

/-! Liu §10.2: the floor measure from stabilizer Haar and an orbit slice.
The orbit map uses left stabilizer cosets and the ambient group acts by right translation. -/

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.FloorHaar

section Shear

variable {H Y : Type*} [Group H] [MeasurableSpace H] [MeasurableSpace Y] [MeasurableMul₂ H]

/-- Multiplication in the stabilizer coordinate by a measurable cocycle preserves its
product with an invariant orbit measure. -/
theorem map_stabilizer_shear (ρ : Measure H) [ρ.IsMulRightInvariant] [SFinite ρ]
    (ν : Measure Y) [SFinite ν] (c : Y → H) (hc : Measurable c)
    (r : Y → Y) (hr : MeasurePreserving r ν ν) :
    Measure.map (fun p : H × Y => (p.1 * c p.2, r p.2)) (ρ.prod ν) = ρ.prod ν := by
  let S (p : H × Y) := (p.1 * c p.2, r p.2)
  have hS : Measurable S := (measurable_fst.mul (hc.comp measurable_snd)).prodMk
    (hr.measurable.comp measurable_snd)
  change Measure.map S (ρ.prod ν) = ρ.prod ν
  ext1 A hA
  let F : H × Y → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
  change (∫⁻ p, F p ∂Measure.map S (ρ.prod ν)) = ∫⁻ p, F p ∂ρ.prod ν
  rw [lintegral_map hF hS]
  change (∫⁻ p, (F ∘ S) p ∂ρ.prod ν) = ∫⁻ p, F p ∂ρ.prod ν
  rw [lintegral_prod_symm _ (hF.comp hS).aemeasurable, lintegral_prod_symm _ hF.aemeasurable]
  have hinner (y : Y) : (∫⁻ h, F (h * c y, r y) ∂ρ) = ∫⁻ h, F (h, r y) ∂ρ := by
    have htest : Measurable (fun h => F (h, r y)) := hF.comp
      (measurable_id.prodMk measurable_const)
    rw [← lintegral_map htest (measurable_mul_const (c y)), map_mul_right_eq_self]
  simp only [Function.comp_apply, S, hinner]
  have houter : Measurable (fun y => ∫⁻ h, F (h, y) ∂ρ) := hF.lintegral_prod_left'
  rw [← lintegral_map houter hr.measurable, hr.map_eq]

end Shear

section Orbit

variable {G Y : Type*} [Group G] [MeasurableSpace G] [MeasurableSpace Y]
  [MeasurableMul₂ G] [MeasurableInv G]

/-- Orbit coordinates. `same_fibre` is the exact left-stabilizer coset criterion, so
the measurable equivalence is derived from a section of the actual orbit map. -/
structure OrbitSection (H : Subgroup G) (Y : Type*) [MeasurableSpace Y] where
  orbit : G → Y
  lift : Y → G
  orbit_measurable : Measurable orbit
  lift_measurable : Measurable lift
  right_inverse : ∀ y, orbit (lift y) = y
  same_fibre : ∀ g k, orbit g = orbit k ↔ g * k⁻¹ ∈ H

variable {H : Subgroup G} (O : OrbitSection H Y)

local instance : MeasurableMul₂ H :=
  ⟨((measurable_subtype_coe.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩

omit [MeasurableMul₂ G] [MeasurableInv G] in
theorem orbit_stabilizer_mul (h : H) (g : G) : O.orbit ((h : G) * g) = O.orbit g := by
  apply (O.same_fibre _ _).2
  simp [mul_assoc]

noncomputable def orbitCoordinates : H × Y ≃ᵐ G where
  toFun p := (p.1 : G) * O.lift p.2
  invFun g := (⟨g * (O.lift (O.orbit g))⁻¹, (O.same_fibre _ _).1
    (O.right_inverse (O.orbit g)).symm⟩, O.orbit g)
  left_inv := by
    rintro ⟨h,y⟩
    have ho : O.orbit ((h : G) * O.lift y) = y :=
      (orbit_stabilizer_mul O h (O.lift y)).trans (O.right_inverse y)
    apply Prod.ext
    · apply Subtype.ext
      change ((h : G) * O.lift y) * (O.lift (O.orbit ((h : G) * O.lift y)))⁻¹ = h
      simp [ho, mul_assoc]
    · exact ho
  right_inv := by intro g; simp [mul_assoc]
  measurable_toFun := (measurable_subtype_coe.comp measurable_fst).mul
    (O.lift_measurable.comp measurable_snd)
  measurable_invFun := ((measurable_id.mul (O.lift_measurable.comp O.orbit_measurable).inv).subtype_mk).prodMk
    O.orbit_measurable

noncomputable def orbitRight (g : G) (y : Y) : Y := O.orbit (O.lift y * g)

noncomputable def orbitCocycle (g : G) (y : Y) : H :=
  ⟨O.lift y * g * (O.lift (orbitRight O g y))⁻¹,
    (O.same_fibre _ _).1 (O.right_inverse (orbitRight O g y)).symm⟩

theorem measurable_orbitCocycle (g : G) : Measurable (orbitCocycle O g) := by
  have hr : Measurable (orbitRight O g) := O.orbit_measurable.comp (O.lift_measurable.mul_const g)
  exact ((O.lift_measurable.mul_const g).mul (O.lift_measurable.comp hr).inv).subtype_mk

theorem floor_cocycle_identity (g : G) (p : H × Y) :
    orbitCoordinates O (p.1 * orbitCocycle O g p.2, orbitRight O g p.2) = orbitCoordinates O p * g := by
  change ((p.1 : G) * (O.lift p.2 * g * (O.lift (orbitRight O g p.2))⁻¹)) *
    O.lift (orbitRight O g p.2) = ((p.1 : G) * O.lift p.2) * g
  group

/-- The single floor convolution of §10.2. -/
noncomputable def floorMeasure (ρ : Measure H) (ν : Measure Y) : Measure G :=
  Measure.map (orbitCoordinates O) (ρ.prod ν)

theorem floorMeasure_right_invariant (ρ : Measure H) [ρ.IsMulRightInvariant] [SFinite ρ]
    (ν : Measure Y) [SFinite ν] (hν : ∀ g, MeasurePreserving (orbitRight O g) ν ν) :
    (floorMeasure O ρ ν).IsMulRightInvariant := by
  constructor
  intro g
  unfold floorMeasure
  rw [Measure.map_map (measurable_mul_const g) (orbitCoordinates O).measurable]
  have hshear := map_stabilizer_shear ρ ν (orbitCocycle O g) (measurable_orbitCocycle O g)
    (orbitRight O g) (hν g)
  have hs : Measurable (fun p : H × Y => (p.1 * orbitCocycle O g p.2, orbitRight O g p.2)) :=
    (measurable_fst.mul ((measurable_orbitCocycle O g).comp measurable_snd)).prodMk
      ((hν g).measurable.comp measurable_snd)
  rw [show ((· * g) ∘ orbitCoordinates O) = (orbitCoordinates O) ∘
      (fun p : H × Y => (p.1 * orbitCocycle O g p.2, orbitRight O g p.2)) from
      funext fun p => (floor_cocycle_identity O g p).symm,
    ← Measure.map_map (orbitCoordinates O).measurable hs, hshear]

/-- Recover the orbit measure by using one measurable stabilizer cell of mass one.
This proves the quotient normalization for the floor measure that was constructed. -/
theorem floorMeasure_cell (ρ : Measure H) (ν : Measure Y) [SFinite ν]
    (A : Set H) (B : Set Y) (hρ : ρ A = 1) :
    floorMeasure O ρ ν ((orbitCoordinates O) '' (A ×ˢ B)) = ν B := by
  unfold floorMeasure
  rw [(orbitCoordinates O).map_apply, Set.preimage_image_eq _ (orbitCoordinates O).injective,
    Measure.prod_prod, hρ, one_mul]

/-- Two orbit measures inducing the same floor measure with the same stabilizer Haar agree. -/
theorem floorMeasure_injective (ρ : Measure H) (ν₁ ν₂ : Measure Y) [SFinite ν₁] [SFinite ν₂]
    (A : Set H) (hρ : ρ A = 1)
    (heq : floorMeasure O ρ ν₁ = floorMeasure O ρ ν₂) : ν₁ = ν₂ := by
  ext1 B _
  rw [← floorMeasure_cell O ρ ν₁ A B hρ, heq, floorMeasure_cell O ρ ν₂ A B hρ]

/-- The normalized quotient is literally the pushforward of the group measure restricted
to the tube over one mass-one stabilizer cell. -/
theorem floor_quotient_recovery (ρ : Measure H) (ν : Measure Y) [SFinite ν]
    (A : Set H) (hρ : ρ A = 1) :
    Measure.map O.orbit ((floorMeasure O ρ ν).restrict
      ((orbitCoordinates O) '' (A ×ˢ (Set.univ : Set Y)))) = ν := by
  ext1 B hB
  rw [Measure.map_apply O.orbit_measurable hB, Measure.restrict_apply (O.orbit_measurable hB)]
  have hset : O.orbit ⁻¹' B ∩ ((orbitCoordinates O) '' (A ×ˢ (Set.univ : Set Y))) =
      (orbitCoordinates O) '' (A ×ˢ B) := by
    ext g
    constructor
    · rintro ⟨hg, ⟨⟨h,y⟩, ⟨hh,_⟩, rfl⟩⟩
      refine ⟨(h,y), ⟨hh, ?_⟩, rfl⟩
      change O.orbit ((h : G) * O.lift y) ∈ B at hg
      rwa [orbit_stabilizer_mul O h, O.right_inverse] at hg
    · rintro ⟨⟨h,y⟩, ⟨hh,hy⟩, rfl⟩
      refine ⟨?_, ⟨(h,y), ⟨hh,trivial⟩, rfl⟩⟩
      change O.orbit ((h : G) * O.lift y) ∈ B
      rwa [orbit_stabilizer_mul O h, O.right_inverse]
  rw [hset, floorMeasure_cell O ρ ν A B hρ]

/-- Changing the chosen lift changes only a stabilizer coordinate. Right invariance of
the stabilizer measure proves the original floor measure is independent of this choice. -/
theorem floorMeasure_section_independent (O' : OrbitSection H Y) (hq : O.orbit = O'.orbit)
    (ρ : Measure H) [ρ.IsMulRightInvariant] [SFinite ρ] (ν : Measure Y) [SFinite ν] :
    floorMeasure O ρ ν = floorMeasure O' ρ ν := by
  let c (y : Y) : H := ⟨O.lift y * (O'.lift y)⁻¹, (O.same_fibre _ _).1 (by
    rw [O.right_inverse, hq, O'.right_inverse])⟩
  have hc : Measurable c := (O.lift_measurable.mul O'.lift_measurable.inv).subtype_mk
  let S (p : H × Y) := (p.1 * c p.2, p.2)
  have hS : Measurable S := (measurable_fst.mul (hc.comp measurable_snd)).prodMk measurable_snd
  have hfactor : ((orbitCoordinates O) : H × Y → G) = (orbitCoordinates O') ∘ S := by
    funext p
    change ((p.1 : G) * O.lift p.2) = ((p.1 : G) * (O.lift p.2 * (O'.lift p.2)⁻¹)) * O'.lift p.2
    group
  unfold floorMeasure
  rw [hfactor, ← Measure.map_map (orbitCoordinates O').measurable hS]
  exact congrArg (Measure.map (orbitCoordinates O'))
    (map_stabilizer_shear ρ ν c hc id (MeasurePreserving.id ν))

end Orbit

#print axioms map_stabilizer_shear
#print axioms floorMeasure_right_invariant
#print axioms floorMeasure_cell
#print axioms floorMeasure_injective
#print axioms floor_quotient_recovery
#print axioms floorMeasure_section_independent

end Liu.FloorHaar
