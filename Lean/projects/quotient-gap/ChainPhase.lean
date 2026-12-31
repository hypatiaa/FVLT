import Mathlib
import FareyRank

namespace ChainPhase

theorem nextDet (x y r s : ℤ) (e : x*s-y*r = 1) :
    y*(2*s-r) - s*(2*y-x) = 1 := by
  linear_combination e

theorem interior (y z s t : ℤ) (hs : 0 < s) (hy : s < y) (hz : 1 < z)
    (e : y*t-s*z = 1) : 0 < t ∧ t < z := by
  have p := mul_pos hs (show 0 < z by omega)
  have q := mul_le_mul_of_nonneg_right (show 1 ≤ y-s by omega) (show 0 ≤ z by omega)
  constructor
  · by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ y by omega) h]
  · by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ y by omega)]

theorem extension (g x y r s n : ℤ) (la : n < g*x) (ua : g*x < 2*n)
    (lb : n < g*y) (ub : g*y < 2*n) (oa : Odd (g*x)) (ob : Odd (g*y))
    (hs : 0 < s) (hy : s < y) (e : x*s-y*r = 1)
    (V : ℤ → Prop) (band : ∀ z, V (g*z) → n < g*z ∧ g*z < 2*n ∧ Odd (g*z) ∧ 1 < z) :
    (∃ z t : ℤ, V (g*z) ∧ 0 < t ∧ t < z ∧ y*t-s*z = 1) ↔ V (2*(g*y)-g*x) := by
  constructor
  · rintro ⟨z,t,hz,_,_,f⟩
    obtain ⟨lc,uc,oc,_⟩ := band z hz
    have h := FareyRank.progression g x y z r s t n la ua lb ub lc uc oa ob oc e f
    rwa [show 2*(g*y)-g*x = g*z by omega]
  · intro hv
    rw [show 2*(g*y)-g*x = g*(2*y-x) by ring] at hv
    have f := nextDet x y r s e
    have p := interior y (2*y-x) s (2*s-r) hs hy (band _ hv).2.2.2 f
    exact ⟨_,_,hv,p.1,p.2,f⟩

theorem lock (a b c : ℤ) (ha : a%6 = 1 ∨ a%6 = 5)
    (hb : b%6 = 1 ∨ b%6 = 5) (hc : c%6 = 1 ∨ c%6 = 5)
    (h : a+c = 2*b) : 6 ∣ b-a := by
  omega

theorem across (C I O : ℝ) :
    (C+I+O)^2 = C^2+I^2+O^2+2*(C*I+C*O+I*O) := by
  ring

theorem energy (L R : ℝ) :
    ((L+R)^2+(L-R)^2)/2 = L^2+R^2 := by
  ring

theorem isolated (L R : ℝ) :
    ((L+R)^2+(L-R)^2)/2 = 0 ↔ L = 0 ∧ R = 0 := by
  rw [energy]
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg L, sq_nonneg R]
  · rintro ⟨rfl,rfl⟩
    norm_num

theorem offset (h : ℝ) (hh : h ≠ 0) :
    3*h*(2/3 + 1/(3*h)) = 2*h+1 := by
  field_simp

end ChainPhase
#print axioms ChainPhase.energy
#print axioms ChainPhase.isolated
#print axioms ChainPhase.offset
#print axioms ChainPhase.nextDet
#print axioms ChainPhase.interior
#print axioms ChainPhase.extension
#print axioms ChainPhase.lock
#print axioms ChainPhase.across
