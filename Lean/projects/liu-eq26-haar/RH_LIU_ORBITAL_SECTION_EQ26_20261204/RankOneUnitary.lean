import HermitianReflections
import Mathlib.Tactic.LinearCombination

/-! A rational local section of the same inverse orbit map. Using the sum vector allows the
rank-one coefficient to absorb the phase of the mixed pairing. -/

namespace LiuOrbitalSection

variable {R V : Type*} [CommRing R] [StarRing R] [AddCommGroup V] [Module R V]

def rankOneUpdate (h : HermitianForm R V) (v : V) (r : R) : Module.End R V :=
  Module.preReflection v (r • h v)

theorem rankOneUpdate_apply (h : HermitianForm R V) (v x : V) (r : R) :
    rankOneUpdate h v r x = x - (r * h v x) • v := by
  rw [rankOneUpdate, Module.preReflection_apply]
  rfl

private theorem rankOneUpdate_comp (h : HermitianForm R V) (v : V) (r s : R)
    (hcoef : s * r * h v v = s + r) (x : V) :
    rankOneUpdate h v s (rankOneUpdate h v r x) = x := by
  rw [rankOneUpdate_apply h v (rankOneUpdate h v r x) s, rankOneUpdate_apply h v x r]
  simp only [map_sub, map_smul, smul_eq_mul]
  have eq : r * h v x + s * (h v x - r * h v x * h v v) = 0 := by
    linear_combination -(h v x) * hcoef
  rw [sub_sub, ← add_smul, eq, zero_smul, sub_zero]

private theorem conjugate_inverse_coefficients (c : Rˣ) (d : R) (hd : d = (c : R) + star (c : R)) :
    star (↑c⁻¹ : R) * (↑c⁻¹ : R) * d = star (↑c⁻¹ : R) + (↑c⁻¹ : R) := by
  have h₁ : (↑c⁻¹ : R) * ↑c = 1 := by simp
  have h₂ : star (↑c⁻¹ : R) * star (c : R) = 1 := by
    rw [← star_mul, Units.mul_inv, star_one]
  rw [hd]
  linear_combination star (↑c⁻¹ : R) * h₁ + (↑c⁻¹ : R) * h₂

private theorem rankOneUpdate_preserves (h : HermitianForm R V) (hs : h.IsSymm)
    (v : V) (r : R) (hcoef : star r * r * h v v = star r + r) (x y : V) :
    h (rankOneUpdate h v r x) (rankOneUpdate h v r y) = h x y := by
  have hxstar : star (h v x) = h x v := hs.eq v x
  simp only [rankOneUpdate_apply, map_sub, LinearMap.map_smulₛₗ, starRingEnd_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_smul, star_mul, hxstar]
  linear_combination (h x v * h v y) * hcoef

/-- For `h(v,v)=c+conj c`, the update with coefficient `c⁻¹` is invertible, with inverse the
same update using `conj(c⁻¹)`. This includes isotropic update vectors. -/
noncomputable def rankOneUnitary (h : HermitianForm R V) (v : V) (c : Rˣ)
    (hc : h v v = (c : R) + star (c : R)) : V ≃ₗ[R] V := by
  let r : R := ↑c⁻¹
  let s : R := star r
  have eq : s * r * h v v = s + r := conjugate_inverse_coefficients c _ hc
  have eq' : r * s * h v v = r + s := by simpa only [mul_comm r s, add_comm r s] using eq
  exact LinearEquiv.ofLinearMap (rankOneUpdate h v r) (rankOneUpdate h v s)
    (LinearMap.ext (rankOneUpdate_comp h v s r eq'))
    (LinearMap.ext (rankOneUpdate_comp h v r s eq))

theorem rankOneUnitary_apply (h : HermitianForm R V) (v x : V) (c : Rˣ)
    (hc : h v v = (c : R) + star (c : R)) :
    rankOneUnitary h v c hc x = x - ((↑c⁻¹ : R) * h v x) • v := rankOneUpdate_apply h v x _

theorem rankOneUnitary_symm_apply (h : HermitianForm R V) (v x : V) (c : Rˣ)
    (hc : h v v = (c : R) + star (c : R)) :
    (rankOneUnitary h v c hc).symm x = x - (star (↑c⁻¹ : R) * h v x) • v :=
  rankOneUpdate_apply h v x _

theorem rankOneUnitary_preserves (h : HermitianForm R V) (hs : h.IsSymm)
    (v : V) (c : Rˣ) (hc : h v v = (c : R) + star (c : R)) (x y : V) :
    h (rankOneUnitary h v c hc x) (rankOneUnitary h v c hc y) = h x y :=
  rankOneUpdate_preserves h hs v _ (conjugate_inverse_coefficients c _ hc) x y

theorem sum_vector_coefficient (h : HermitianForm R V) (hs : h.IsSymm)
    (a e : V) (hnorm : h e e = h a a) :
    h (a+e) (a+e) = h (a+e) e + star (h (a+e) e) := by
  have h₁ : star (h a e) = h e a := hs.eq a e
  have h₂ : star (h a a) = h a a := hs.eq a a
  simp only [map_add, LinearMap.add_apply, star_add, h₁, h₂, hnorm]
  ring

/-- On the neighborhood where `h(a+e,e)` is a unit, this map sends `e` to `a`.
The same norm as `a` is the sole quadric constraint. -/
noncomputable def rationalMove (h : HermitianForm R V) (hs : h.IsSymm) (a e : V) (q c : Rˣ)
    (hq : h a a = (q : R)) (hnorm : h e e = h a a) (hc : h (a+e) e = (c : R)) : V ≃ₗ[R] V :=
  (rankOneUnitary h (a+e) c (by rw [← hc]; exact sum_vector_coefficient h hs a e hnorm)).trans
    (hermitianReflection h a q hq)

theorem rationalMove_preserves (h : HermitianForm R V) (hs : h.IsSymm) (a e : V) (q c : Rˣ)
    (hq : h a a = (q : R)) (hnorm : h e e = h a a) (hc : h (a+e) e = (c : R)) (x y : V) :
    h (rationalMove h hs a e q c hq hnorm hc x)
      (rationalMove h hs a e q c hq hnorm hc y) = h x y := by
  simp only [rationalMove, LinearEquiv.trans_apply, rankOneUnitary_preserves h hs,
    hermitianReflection_preserves h hs]

theorem rationalMove_sends_to_base (h : HermitianForm R V) (hs : h.IsSymm) (a e : V) (q c : Rˣ)
    (hq : h a a = (q : R)) (hnorm : h e e = h a a) (hc : h (a+e) e = (c : R)) :
    rationalMove h hs a e q c hq hnorm hc e = a := by
  have hstep (hC : h (a+e) (a+e) = (c : R) + star (c : R)) :
      rankOneUnitary h (a+e) c hC e = -a := by
    rw [rankOneUnitary_apply, hc]
    simp only [Units.inv_mul, one_smul]
    abel
  rw [rationalMove, LinearEquiv.trans_apply, hstep, map_neg]
  simp [hermitianReflection]

#print axioms rankOneUnitary_preserves
#print axioms rationalMove_preserves
#print axioms rationalMove_sends_to_base

end LiuOrbitalSection
