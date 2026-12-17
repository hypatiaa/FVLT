import Mathlib
namespace GardenGeometry
open Real
noncomputable section

-- Squared distances in H(r,t) = (r cos(wt), r sin(wt), t).
def H (w r t : ℝ) := (r*cos (w*t), r*sin (w*t), t)
def sq (x y : ℝ × ℝ × ℝ) :=
  (x.1-y.1)^2 + (x.2.1-y.2.1)^2 + (x.2.2-y.2.2)^2

theorem chord (w r t s u : ℝ) :
    sq (H w r t) (H w s u) =
      r^2+s^2-2*r*s*cos (w*(u-t))+(t-u)^2 := by
  simp only [sq,H,mul_sub,Real.cos_sub]
  linear_combination r^2 * Real.sin_sq_add_cos_sq (w*t) +
    s^2 * Real.sin_sq_add_cos_sq (w*u)

theorem orange_return :
    sq (H (2*π*10) (1/5) (2/5)) (H (2*π*10) (1/2) (1/2)) =
    sq (H 0 (1/5) (2/5)) (H 0 (1/2) (1/2)) := by
  rw [chord,chord,show 2*π*10*(1/2-2/5) = 2*π by ring, Real.cos_two_pi,
    zero_mul,Real.cos_zero]

theorem orange_stretches :
    sq (H (2*π*5) (1/5) (2/5)) (H (2*π*5) (1/2) (1/2)) = 1/2 ∧
    sq (H 0 (1/5) (2/5)) (H 0 (1/2) (1/2)) = 1/10 := by
  rw [chord,chord,show 2*π*5*(1/2-2/5) = π by ring,Real.cos_pi]
  norm_num

theorem periodic_wire (c d t u k : ℝ) (h : c*d*(u-t) = 1) :
    sq (H (2*π*(k+c*d)) (1/c) t) (H (2*π*(k+c*d)) (1/d) u) =
    sq (H (2*π*k) (1/c) t) (H (2*π*k) (1/d) u) := by
  rw [chord,chord,show 2*π*(k+c*d)*(u-t) = 2*π*k*(u-t)+2*π by
    linear_combination 2*π*h,Real.cos_add_two_pi]

theorem metric {r t : ℝ → ℝ} {x a b : ℝ} (w : ℝ)
    (hr : HasDerivAt r a x) (ht : HasDerivAt t b x) :
    let p := fun y => H w (r y) (t y)
    (deriv (fun y => (p y).1) x)^2 + (deriv (fun y => (p y).2.1) x)^2 +
    (deriv (fun y => (p y).2.2) x)^2 = a^2 + (1+(w*r x)^2)*b^2 := by
  dsimp only [H]
  erw [(hr.mul (ht.const_mul w).cos).deriv,(hr.mul (ht.const_mul w).sin).deriv,ht.deriv]
  linear_combination (a^2+(w*r x*b)^2)*Real.sin_sq_add_cos_sq (w*t x)

-- The segment joining the orange beads cannot lie on the sheet at ten turns.
theorem orange_midpoint_off (r : ℝ) (hr : 0 ≤ r) :
    (H (2*π*10) r (9/20)).1 ≠
      ((H (2*π*10) (1/5) (2/5)).1 + (H (2*π*10) (1/2) (1/2)).1)/2 := by
  dsimp only [H]
  rw [show 2*π*10*(9/20) = π+4*(2*π) by ring,
      show 2*π*10*(2/5) = 0+4*(2*π) by ring,
      show 2*π*10*(1/2) = 0+5*(2*π) by ring]
  simp only [show (4:ℝ) = ↑(4:ℕ) by norm_num,show (5:ℝ) = ↑(5:ℕ) by norm_num,
    Real.cos_add_nat_mul_two_pi, Real.cos_pi, Real.cos_zero]
  norm_num
  linarith

-- Shadow lamp, using the diagonal (-1,1) in the blue/gold plane.
theorem lamp (θ : ℝ) :
    (sin θ - cos θ)^2 + (sin θ + cos θ)^2 = 2 := by
  linear_combination 2*Real.sin_sq_add_cos_sq θ
theorem lamp_examples : sin (π/4)-cos (π/4) = 0 ∧
    (sin (π-π/4)-cos (π-π/4))^2 = 2 := by
  rw [Real.sin_pi_sub,Real.cos_pi_sub,Real.sin_pi_div_four,Real.cos_pi_div_four]
  constructor
  · ring
  · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem scores : √(2:ℝ)+√2 < √(3*3) ∧ √2+√2 = √(4*2) := by
  rw [Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 3), show (4:ℝ)*2=2^2*2 by ring,
    Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  constructor
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · ring

end
end GardenGeometry
