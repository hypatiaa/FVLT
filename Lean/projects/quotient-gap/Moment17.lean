import Mathlib

namespace Moment17

theorem square_peak (p : ℤ) :
    (p^2 - 256) * (1089 - p^2) ≤ 173460 := by
  have h : p^2 ≤ 625 ∨ 676 ≤ p^2 := by
    by_cases a : p ≤ -26
    · right
      nlinarith
    by_cases b : 26 ≤ p
    · right
      nlinarith
    left
    have u : -25 ≤ p := by omega
    have v : p ≤ 25 := by omega
    nlinarith
  rcases h with h | h
  · nlinarith [mul_nonneg (show 0 ≤ 669 - p^2 by omega) (show 0 ≤ 676 - p^2 by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ p^2 - 669 by omega) (show 0 ≤ p^2 - 676 by omega)]

theorem band_minorant (p : ℤ) (z : ℤ)
    (low : p^2 ≤ 256 → z ≤ 256) (high : 1089 ≤ p^2 → 1089 ≤ z)
    (inside : 256 < p^2 → p^2 < 1089 → z = p^2) :
    1345*z - z^2 - 278784 ≤ if 256 < p^2 ∧ p^2 < 1089 then 173460 else 0 := by
  split
  · next h =>
      rw [inside h.1 h.2]
      nlinarith [square_peak p]
  · next h =>
      by_cases b : p^2 ≤ 256
      · nlinarith [low b]
      · have t := high (by omega)
        nlinarith

theorem four_point_bound (a b c u v w r A D B m h : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (mass : u + v + w + r = 1)
    (second : A*v + D*w + B*r = m)
    (fourth : A^2*v + D^2*w + B^2*r = h)
    (p0 : a ≤ 0) (pa : a + b*A + c*A^2 ≤ 0)
    (pd : a + b*D + c*D^2 ≤ 0) (pB : a + b*B + c*B^2 ≤ 0) :
    a + b*m + c*h ≤ 0 := by
  have eq : a + b*m + c*h = a*u + (a + b*A + c*A^2)*v +
      (a + b*D + c*D^2)*w + (a + b*B + c*B^2)*r := by
    rw [← second, ← fourth]
    linear_combination -a * mass
  rw [eq]
  exact add_nonpos (add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg p0 hu)
    (mul_nonpos_of_nonpos_of_nonneg pa hv)) (mul_nonpos_of_nonpos_of_nonneg pd hw))
    (mul_nonpos_of_nonpos_of_nonneg pB hr)

theorem obstacle (a b c u v w r B m h : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (mass : u + v + w + r = 1)
    (second : 256*v + 1089*w + B*r = m)
    (fourth : 256^2*v + 1089^2*w + B^2*r = h)
    (p0 : a ≤ 0) (p16 : a + b*256 + c*256^2 ≤ 0)
    (p33 : a + b*1089 + c*1089^2 ≤ 0) (pB : a + b*B + c*B^2 ≤ 0) :
    a + b*m + c*h ≤ 0 := by
  exact four_point_bound a b c u v w r 256 1089 B m h hu hv hw hr mass second fourth p0 p16 p33 pB

end Moment17

#print axioms Moment17.square_peak
#print axioms Moment17.band_minorant
#print axioms Moment17.four_point_bound
#print axioms Moment17.obstacle
