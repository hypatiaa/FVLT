import RankOneUnitary
import OrbitalQuadric
import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Star

/-! Continuous sections of the inverse Hermitian orbit map over the open-units chart. -/

open Set Topology

namespace LiuOrbitalSection

variable {R V : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]

def normQuadric (h : HermitianForm R V) (q : R) : Set V := {v | h v v = q}

def HermitianLift (h : HermitianForm R V) :=
  {g : V ≃ₗ[R] V // ∀ x y, h (g x) (g y) = h x y}

def liftCoordinates {h : HermitianForm R V} (g : HermitianLift h) : (V → V) × (V → V) :=
  ((g.1 : V → V), (g.1.symm : V → V))

instance {h : HermitianForm R V} [TopologicalSpace V] : TopologicalSpace (HermitianLift h) :=
  TopologicalSpace.induced liftCoordinates inferInstance

def inverseOrbit {h : HermitianForm R V} {q : R} (z : V) (hz : h z z = q) (g : HermitianLift h) :
    normQuadric h q :=
  ⟨g.1.symm z, (g.2 (g.1.symm z) (g.1.symm z)).symm.trans (by simp [hz])⟩

theorem continuous_inverseOrbit {h : HermitianForm R V} {q : R} [TopologicalSpace V]
    (z : V) (hz : h z z = q) : Continuous (inverseOrbit (h := h) z hz) := by
  have hc : Continuous (liftCoordinates (h := h)) := continuous_induced_dom
  exact ((continuous_apply z).comp (continuous_snd.comp hc)).subtype_mk _

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R] [ContinuousStar R]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V]

omit [IsOpenUnits R] [ContinuousStar R] in
private theorem continuous_reflection_fixed (h : HermitianForm R V)
    (hh : Continuous fun p : V × V => h p.1 p.2) (a : V) (q : Rˣ) (hq : h a a = (q : R)) :
    Continuous (hermitianReflection h a q hq : V → V) := by
  change Continuous (fun x => hermitianReflection h a q hq x)
  simp only [hermitianReflection_apply]
  exact continuous_id.sub (((continuous_const (y := (2 : R) * (↑q⁻¹ : R))).mul
    (hh.comp (continuous_const.prodMk continuous_id))).smul continuous_const)

omit [TopologicalSpace R] [IsTopologicalRing R] [IsOpenUnits R] [ContinuousStar R]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul R V] in
private theorem rationalMove_symm_eval (h : HermitianForm R V) (hs : h.IsSymm) (a e : V)
    (q c : Rˣ) (hq : h a a = (q : R)) (hnorm : h e e = h a a)
    (hc : h (a+e) e = (c : R)) (x : V) :
    (rationalMove h hs a e q c hq hnorm hc).symm x =
      let y := hermitianReflection h a q hq x
      y - (star (↑c⁻¹ : R) * h (a+e) y) • (a+e) := by
  simp only [rationalMove, LinearEquiv.symm_trans_apply, hermitianReflection, Module.reflection_symm,
    rankOneUnitary_symm_apply]

/-- Build a local continuous section around any same-norm vector with a chosen lift. The
nonzero denominator at the center is `2 * h(a,a)`, a unit even in the dyadic local field. -/
theorem exists_local_rational_orbit_section (h : HermitianForm R V) (hs : h.IsSymm)
    (hh : Continuous fun p : V × V => h p.1 p.2) (q : Rˣ)
    (h2 : IsUnit (2 : R)) (z : V) (hz : h z z = (q : R))
    (a : normQuadric h (q : R)) (l₀ : HermitianLift h)
    (hl₀ : l₀.1 a = z) (hl₀c : Continuous (l₀.1 : V → V)) :
    ∃ U : Set (normQuadric h (q : R)), IsOpen U ∧ a ∈ U ∧
      ∃ s : U → HermitianLift h, Continuous s ∧ ∀ x : U, inverseOrbit z hz (s x) = x := by
  classical
  let coeff (x : normQuadric h (q : R)) : R := h ((a : V) + (x : V)) (x : V)
  have hcoeff : Continuous coeff := hh.comp ((continuous_const.add continuous_subtype_val).prodMk
    continuous_subtype_val)
  let U := coeff ⁻¹' range (Units.val : Rˣ → R)
  have huOpen : IsOpen U := IsOpenUnits.isOpenEmbedding_unitsVal.isOpen_range.preimage hcoeff
  have hqa : h (a : V) a = (q : R) := a.property
  have haU : a ∈ U := by
    refine ⟨h2.unit * q, ?_⟩
    change (↑(h2.unit * q) : R) = h ((a : V) + (a : V)) (a : V)
    simp only [Units.val_mul, IsUnit.unit_spec, map_add, LinearMap.add_apply, hqa, two_mul]
  let c (x : U) : Rˣ := Classical.choose x.property
  have hc (x : U) : coeff x = (c x : R) := (Classical.choose_spec x.property).symm
  have hcc : Continuous c := by
    apply IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.isInducing.continuous_iff.mpr
    change Continuous (fun x : U => (c x : R))
    simp only [← hc]
    exact hcoeff.comp continuous_subtype_val
  let e (x : U) : V := ((x : normQuadric h (q : R)) : V)
  have he : Continuous e := continuous_subtype_val.comp continuous_subtype_val
  have hce (x : U) : h ((a : V)+e x) (e x) = (c x : R) := hc x
  have hnorm (x : U) : h (e x) (e x) = h (a : V) a := by rw [hqa]; exact x.val.property
  let move (x : U) := rationalMove h hs (a : V) (e x) q (c x) hqa (hnorm x) (hce x)
  let s (x : U) : HermitianLift h :=
    ⟨(move x).trans l₀.1, fun y z =>
      (l₀.2 ((move x) y) ((move x) z)).trans (rationalMove_preserves h hs _ _ _ _ _ _ _ y z)⟩
  have huI : Continuous (fun x => (↑(c x)⁻¹ : R)) := Units.continuous_val.comp hcc.inv
  have hv : Continuous (fun x : U => (a : V) + e x) := continuous_const.add he
  have hRc := continuous_reflection_fixed h hh (a : V) q hqa
  have hout (t : V) : Continuous (fun x => (s x).1 t) := by
    change Continuous (fun x => l₀.1 (hermitianReflection h (a : V) q hqa
      (rankOneUnitary h ((a : V)+e x) (c x) _ t)))
    simp only [rankOneUnitary_apply]
    exact hl₀c.comp (hRc.comp (continuous_const.sub
      ((huI.mul (hh.comp (hv.prodMk continuous_const))).smul hv)))
  have hinv (t : V) : Continuous (fun x => (s x).1.symm t) := by
    change Continuous (fun x => ((move x).trans l₀.1).symm t)
    simp only [LinearEquiv.symm_trans_apply, move, rationalMove_symm_eval]
    exact continuous_const.sub ((huI.star.mul (hh.comp (hv.prodMk continuous_const))).smul hv)
  have hsCont : Continuous s := by
    apply continuous_induced_rng.mpr
    exact (continuous_pi hout).prodMk (continuous_pi hinv)
  refine ⟨U, huOpen, haU, s, hsCont, ?_⟩
  intro x
  apply Subtype.ext
  exact inverse_orbit_of_section (move x) l₀.1 (e x) a z
    (rationalMove_sends_to_base h hs _ _ _ _ _ _ _) hl₀

/-- When every point of the quadric has a continuous isometric lift, the inverse orbit map
has a local section everywhere and is a quotient map. -/
theorem quotient_inverseOrbit_of_continuous_lifts (h : HermitianForm R V) (hs : h.IsSymm)
    (hh : Continuous fun p : V × V => h p.1 p.2) (q : Rˣ) (h2 : IsUnit (2 : R))
    (z : V) (hz : h z z = (q : R))
    (hex : ∀ a : normQuadric h (q : R), ∃ g : HermitianLift h, g.1 a = z ∧ Continuous (g.1 : V → V)) :
    IsQuotientMap (inverseOrbit z hz) := by
  apply LiuOrbitalStep.quotientMap_of_local_sections _ (continuous_inverseOrbit z hz)
  intro a
  obtain ⟨g, hg, hgc⟩ := hex a
  exact exists_local_rational_orbit_section h hs hh q h2 z hz a g hg hgc

omit [IsOpenUnits R] [ContinuousStar R] in
private theorem rationalMove_continuous_fixed (h : HermitianForm R V) (hs : h.IsSymm)
    (hh : Continuous fun p : V × V => h p.1 p.2)
    (a e : V) (q c : Rˣ) (hq : h a a = (q : R)) (hnorm : h e e = h a a)
    (hc : h (a+e) e = (c : R)) :
    Continuous (rationalMove h hs a e q c hq hnorm hc : V → V) := by
  change Continuous (fun x : V => hermitianReflection h a q hq
    (rankOneUnitary h (a+e) c _ x))
  simp only [rankOneUnitary_apply]
  exact (continuous_reflection_fixed h hh a q hq).comp (continuous_id.sub
    (((continuous_const (y := (↑c⁻¹ : R))).mul
      (hh.comp (continuous_const.prodMk continuous_id))).smul continuous_const))

omit [IsOpenUnits R] [ContinuousStar R] in
/-- A norm-one phase with unit sum pairing gives a continuous global lift of this quadric
point. Only a phase choice is needed for points outside the local chart at the base. -/
theorem exists_lift_of_unit_sum_pairing (h : HermitianForm R V) (hs : h.IsSymm)
    (hh : Continuous fun p : V × V => h p.1 p.2) (q : Rˣ) (z a : V)
    (hz : h z z = (q : R)) (ha : h a a = (q : R)) (phase : Rˣ)
    (hphase : star (phase : R) * (phase : R) = 1)
    (hcoef : IsUnit (h (z+(phase : R) • a) ((phase : R) • a))) :
    ∃ g : HermitianLift h, g.1 a = z ∧ Continuous (g.1 : V → V) := by
  have phase_pres (x y : V) : h ((phase : R) • x) ((phase : R) • y) = h x y := by
    simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
    rw [← mul_assoc, mul_comm (phase : R) (star (phase : R)), hphase, one_mul]
  let c := hcoef.unit
  have hc : h (z+(phase : R) • a) ((phase : R) • a) = (c : R) := hcoef.unit_spec.symm
  have norm_eq : h ((phase : R) • a) ((phase : R) • a) = h z z := by rw [phase_pres, ha, hz]
  let move := rationalMove h hs z ((phase : R) • a) q c hz norm_eq hc
  let forward : V ≃ₗ[R] V := (LinearEquiv.smulOfUnit phase).trans move
  refine ⟨⟨forward, ?_⟩, ?_, ?_⟩
  · intro x y
    change h (move ((phase : R) • x)) (move ((phase : R) • y)) = h x y
    rw [rationalMove_preserves, phase_pres]
  · exact rationalMove_sends_to_base h hs z _ q c hz norm_eq hc
  · exact (rationalMove_continuous_fixed h hs hh z _ q c hz norm_eq hc).comp
      (continuous_const.smul continuous_id)

end Topology

section Field

variable {F M : Type*} [Field F] [StarRing F] [CharZero F] [TopologicalSpace F]
  [IsTopologicalRing F] [IsOpenUnits F] [ContinuousStar F]
  [AddCommGroup M] [Module F M] [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousSMul F M]

/-- Over one field, identity and sign change suffice to cover the entire nonzero quadric. -/
theorem quotient_inverseOrbit_field (h : HermitianForm F M) (hs : h.IsSymm)
    (hh : Continuous fun p : M × M => h p.1 p.2) (q : Fˣ) (z : M) (hz : h z z = (q : F)) :
    IsQuotientMap (inverseOrbit z hz) := by
  apply quotient_inverseOrbit_of_continuous_lifts h hs hh q (isUnit_iff_ne_zero.mpr two_ne_zero) z hz
  intro a
  by_cases hc : h (z+(a : M)) (a : M) = 0
  · have hc' : h (z + - (a : M)) (- (a : M)) = 2 * (q : F) := by
      have ha : h (a : M) (a : M) = (q : F) := a.property
      simp only [map_add, LinearMap.add_apply, ha] at hc
      simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, ha]
      linear_combination -hc
    apply exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property (-1) (by simp)
    have hscl : (↑(-1 : Fˣ) : F) • (a : M) = -(a : M) := by simp
    rw [hscl, hc']
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero (Units.ne_zero q))
  · apply exists_lift_of_unit_sum_pairing h hs hh q z a hz a.property 1 (by simp)
    simpa using (isUnit_iff_ne_zero.mpr hc)

end Field

#print axioms continuous_inverseOrbit
#print axioms exists_local_rational_orbit_section
#print axioms quotient_inverseOrbit_of_continuous_lifts
#print axioms quotient_inverseOrbit_field

end LiuOrbitalSection
