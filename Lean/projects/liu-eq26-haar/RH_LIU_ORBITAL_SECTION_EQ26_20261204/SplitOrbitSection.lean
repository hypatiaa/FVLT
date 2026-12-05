import ContinuousOrbitSection
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-! Split local factors. A norm-one split scalar avoids the two bad denominators. -/

open Set Topology

namespace LiuOrbitalSection

variable {F R V : Type*} [Field F] [CharZero F] [CommRing R] [StarRing R]

omit [CharZero F] [StarRing R] in
private theorem isUnit_of_split_pair (ξ : R ≃+* F × F) {r : R}
    (hr₁ : (ξ r).1 ≠ 0) (hr₂ : (ξ r).2 ≠ 0) : IsUnit r := by
  have h : IsUnit (ξ r) := Prod.isUnit_iff.mpr
    ⟨isUnit_iff_ne_zero.mpr hr₁, isUnit_iff_ne_zero.mpr hr₂⟩
  have hi := h.map ξ.symm.toMonoidHom
  change IsUnit (ξ.symm (ξ r)) at hi
  rwa [ξ.symm_apply_apply] at hi

/-- For the swap involution, the phase `(t,t⁻¹)` keeps the norm one. At most two nonzero
values of `t` make a component of the new sum pairing vanish. -/
theorem exists_split_unit_phase (ξ : R ≃+* F × F)
    (hξ : ∀ r : R, ξ (star r) = (ξ r).swap) (q : Rˣ) (b : R) :
    ∃ phase : Rˣ, star (phase : R) * (phase : R) = 1 ∧ IsUnit ((q : R) + (phase : R) * b) := by
  classical
  let q₁ := (ξ (q : R)).1
  let q₂ := (ξ (q : R)).2
  let b₁ := (ξ b).1
  let b₂ := (ξ b).2
  obtain ⟨hq₁, hq₂⟩ := Prod.isUnit_iff.mp (q.isUnit.map ξ.toMonoidHom)
  have hq1 : q₁ ≠ 0 := hq₁.ne_zero
  have hq2 : q₂ ≠ 0 := hq₂.ne_zero
  let : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, -q₁ / b₁, -b₂ / q₂} : Finset F)
  have ht0 : t ≠ 0 := fun eq => ht (by simp [eq])
  have ht₁ : t ≠ -q₁ / b₁ := fun eq => ht (by simp [eq])
  have ht₂ : t ≠ -b₂ / q₂ := fun eq => ht (by simp [eq])
  have hf₁ : q₁ + t*b₁ ≠ 0 := by
    intro h
    by_cases hb : b₁ = 0
    · exact hq1 (by simpa only [hb, mul_zero, add_zero] using h)
    · apply ht₁
      apply (eq_div_iff hb).mpr
      linear_combination h
  have hf₂ : q₂ + t⁻¹*b₂ ≠ 0 := by
    intro h
    apply ht₂
    apply (eq_div_iff hq2).mpr
    have hmul := congrArg (t * ·) h
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul, mul_zero] at hmul
    linear_combination hmul
  let s : R := ξ.symm (t,t⁻¹)
  have hs : ξ s = (t,t⁻¹) := ξ.apply_symm_apply _
  have hnorm : star s * s = 1 := by
    apply ξ.injective
    rw [map_mul, map_one, hξ, hs]
    ext <;> simp [ht0]
  let phase : Rˣ := ⟨s, star s, by rw [mul_comm, hnorm], hnorm⟩
  refine ⟨phase, hnorm, isUnit_of_split_pair ξ ?_ ?_⟩
  · change (ξ ((q : R) + s*b)).1 ≠ 0
    rw [map_add, map_mul, hs]
    exact hf₁
  · change (ξ ((q : R) + s*b)).2 ≠ 0
    rw [map_add, map_mul, hs]
    exact hf₂

variable [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R] [ContinuousStar R]
  [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]

/-- The continuous inverse orbit map is a quotient map on the entire split nonzero quadric. -/
theorem quotient_inverseOrbit_split (ξ : R ≃+* F × F)
    (hξ : ∀ r : R, ξ (star r) = (ξ r).swap)
    (h : HermitianForm R V) (hh : Continuous fun p : V × V => h p.1 p.2) (hs : h.IsSymm)
    (q : Rˣ) (z : V) (hz : h z z = (q : R)) : IsQuotientMap (inverseOrbit z hz) := by
  have h2 : IsUnit (2 : R) := by
    have htwo : ξ (2 : R) = (2,2) := by
      change ξ ((2 : ℕ) : R) = (2,2)
      rw [map_natCast]
      rfl
    exact isUnit_of_split_pair ξ (by simpa only [htwo] using (two_ne_zero : (2 : F) ≠ 0))
      (by simpa only [htwo] using (two_ne_zero : (2 : F) ≠ 0))
  apply quotient_inverseOrbit_of_continuous_lifts h hs hh q h2 z hz
  intro a
  obtain ⟨phase, hp, hcoef⟩ := exists_split_unit_phase ξ hξ q (h z (a : V))
  apply exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property phase hp
  have hpair : h (z+(phase : R) • (a : V)) ((phase : R) • (a : V)) =
      (q : R) + (phase : R) * h z (a : V) := by
    have ha : h (a : V) a = (q : R) := a.property
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, starRingEnd_apply,
      LinearMap.smul_apply, smul_eq_mul, map_smul, ha]
    linear_combination ((q : R)) * hp
  rw [hpair]
  exact hcoef

#print axioms exists_split_unit_phase
#print axioms quotient_inverseOrbit_split

end LiuOrbitalSection
