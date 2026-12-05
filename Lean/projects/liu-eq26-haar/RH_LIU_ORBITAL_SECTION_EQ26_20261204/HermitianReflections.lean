import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Liu §10.4. The section is the product of a norm-one phase and two Hermitian reflections. -/

namespace LiuOrbitalSection

variable {R V : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]

abbrev HermitianForm (R V : Type*) [CommRing R] [StarRing R] [AddCommGroup V] [Module R V] :=
  V →ₗ⋆[R] V →ₗ[R] R

def reflectionFunctional (h : HermitianForm R V) (v : V) (q : Rˣ) : Module.Dual R V :=
  (2 * (↑q⁻¹ : R)) • h v

private theorem reflectionFunctional_self (h : HermitianForm R V) (v : V) (q : Rˣ)
    (hq : h v v = (q : R)) : reflectionFunctional h v q v = 2 := by
  simp [reflectionFunctional, hq, mul_assoc]

/-- Reflection in a vector whose self-pairing is a unit of the base ring. -/
noncomputable def hermitianReflection (h : HermitianForm R V) (v : V) (q : Rˣ)
    (hq : h v v = (q : R)) : V ≃ₗ[R] V :=
  Module.reflection (reflectionFunctional_self h v q hq)

theorem hermitianReflection_apply (h : HermitianForm R V) (v x : V) (q : Rˣ)
    (hq : h v v = (q : R)) :
    hermitianReflection h v q hq x = x - ((2 * (↑q⁻¹ : R)) * h v x) • v := by
  rw [hermitianReflection, Module.reflection_apply]
  rfl

private theorem star_coe_inv_of_star_coe (q : Rˣ) (hq : star (q : R) = q) :
    star (↑q⁻¹ : R) = (↑q⁻¹ : R) := by
  have he : star (↑q⁻¹ : R) * (q : R) = 1 := by
    rw [← hq, ← star_mul]
    simp
  calc
    star (↑q⁻¹ : R) = star (↑q⁻¹ : R) * ((q : R) * ↑q⁻¹) := by simp
    _ = (↑q⁻¹ : R) := by rw [← mul_assoc, he, one_mul]

/-- A reflection preserves the original Hermitian pairing in both variables. -/
theorem hermitianReflection_preserves (h : HermitianForm R V) (hs : h.IsSymm)
    (v : V) (q : Rˣ) (hq : h v v = (q : R)) (x y : V) :
    h (hermitianReflection h v q hq x) (hermitianReflection h v q hq y) = h x y := by
  have hqstar : star (q : R) = q := by rw [← hq]; exact hs.eq v v
  have hxstar : star (h v x) = h x v := hs.eq v x
  have hcstar : star (2 * (↑q⁻¹ : R)) = 2 * (↑q⁻¹ : R) := by
    rw [star_mul, star_coe_inv_of_star_coe q hqstar, star_ofNat, mul_comm]
  have hcancel : (↑q⁻¹ : R) * (q : R) = 1 := by simp
  simp only [hermitianReflection_apply, map_sub, LinearMap.map_smulₛₗ, starRingEnd_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_smul, star_mul, hxstar, hq]
  simp only [star_mul] at hcstar
  rw [hcstar]
  linear_combination (4 * (↑q⁻¹ : R) * h x v * h v y) * hcancel

/-- The sum vector's reflection exchanges the equal-norm vectors up to the same minus sign.
The equation on the mixed pairing is the phase-aligned condition. -/
theorem reflection_sum_sends_right_to_neg_left (h : HermitianForm R V)
    (a x : V) (q : Rˣ) (hxx : h x x = h a a) (hax : h a x = h x a)
    (hq : h (a+x) (a+x) = (q : R)) : hermitianReflection h (a+x) q hq x = -a := by
  have hcoeff : (2 : R) * h (a+x) x = (q : R) := by
    rw [← hq]
    simp only [map_add, LinearMap.add_apply, hxx, ← hax]
    ring
  rw [hermitianReflection_apply, mul_right_comm (2 : R), hcoeff]
  simp only [Units.mul_inv, one_smul]
  abel

/-- A square root of the normalized conjugate pairing aligns it once its norm is one. -/
theorem phase_aligns_pairing (b : R) (phase : Rˣ) (hunit : star (phase : R) * (phase : R) = 1)
    (hsq : (phase : R)^2 * b = star b) : star ((phase : R) * b) = (phase : R) * b := by
  rw [star_mul, ← hsq]
  linear_combination ((phase : R) * b) * hunit

private theorem phase_preserves (h : HermitianForm R V) (phase : Rˣ)
    (hunit : star (phase : R) * (phase : R) = 1) (x y : V) :
    h ((phase : R) • x) ((phase : R) • y) = h x y := by
  simp only [LinearMap.map_smulₛₗ, starRingEnd_apply, LinearMap.smul_apply, smul_eq_mul, map_smul]
  rw [← mul_assoc, mul_comm (phase : R) (star (phase : R)), hunit, one_mul]

/-- The realigned moving vector is first reflected in its sum with the base vector, and then
in the base vector itself. -/
noncomputable def twoReflectionMove (h : HermitianForm R V) (a e : V) (phase q₀ q₁ : Rˣ)
    (hq₀ : h a a = (q₀ : R)) (hq₁ : h (a+(phase : R) • e) (a+(phase : R) • e) = (q₁ : R)) :
    V ≃ₗ[R] V :=
  ((LinearEquiv.smulOfUnit phase).trans (hermitianReflection h (a+(phase : R) • e) q₁ hq₁)).trans
    (hermitianReflection h a q₀ hq₀)

theorem twoReflectionMove_preserves (h : HermitianForm R V) (hs : h.IsSymm)
    (a e : V) (phase q₀ q₁ : Rˣ) (hq₀ : h a a = (q₀ : R))
    (hq₁ : h (a+(phase : R) • e) (a+(phase : R) • e) = (q₁ : R))
    (hunit : star (phase : R) * (phase : R) = 1) (x y : V) :
    h (twoReflectionMove h a e phase q₀ q₁ hq₀ hq₁ x)
      (twoReflectionMove h a e phase q₀ q₁ hq₀ hq₁ y) = h x y := by
  simp only [twoReflectionMove, LinearEquiv.trans_apply, hermitianReflection_preserves h hs]
  exact phase_preserves h phase hunit x y

theorem twoReflectionMove_sends_to_base (h : HermitianForm R V) (hs : h.IsSymm)
    (a e : V) (phase q₀ q₁ : Rˣ) (hq₀ : h a a = (q₀ : R))
    (hq₁ : h (a+(phase : R) • e) (a+(phase : R) • e) = (q₁ : R)) (hnorm : h e e = h a a)
    (hunit : star (phase : R) * (phase : R) = 1) (hsq : (phase : R)^2 * h a e = star (h a e)) :
    twoReflectionMove h a e phase q₀ q₁ hq₀ hq₁ e = a := by
  have hmix : h a ((phase : R) • e) = h ((phase : R) • e) a := by
    rw [← (show star (h a ((phase : R) • e)) = h ((phase : R) • e) a from hs.eq a _),
      map_smul, smul_eq_mul, phase_aligns_pairing _ _ hunit hsq]
  have hnorm' : h ((phase : R) • e) ((phase : R) • e) = h a a := (phase_preserves h phase hunit e e).trans hnorm
  change hermitianReflection h a q₀ hq₀
    (hermitianReflection h (a+(phase : R) • e) q₁ hq₁ ((phase : R) • e)) = a
  rw [reflection_sum_sends_right_to_neg_left h a _ q₁ hnorm' hmix hq₁, map_neg]
  simp [hermitianReflection]

omit [StarRing R] in
/-- The inverse orbit map sends the constructed lift to the requested vector. -/
theorem inverse_orbit_of_section (s l₀ : V ≃ₗ[R] V) (e a z : V)
    (hs : s e = a) (hl : l₀ a = z) : (s.trans l₀).symm z = e := by
  apply (s.trans l₀).injective
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply, hs, hl]

#print axioms hermitianReflection_preserves
#print axioms twoReflectionMove_preserves
#print axioms twoReflectionMove_sends_to_base
#print axioms inverse_orbit_of_section

end LiuOrbitalSection
