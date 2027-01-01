import Mathlib
namespace DiagStrip
open Finset

theorem numerator (a b c d : ℝ) :
    min b d - max a c = min (min (b-a) (b-c)) (min (d-a) (d-c)) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem branch (r t b l u : ℝ) (p : 0 < r) (h : 0 < t) :
    (b+u)/(r+t) - (b-l)/r = ((l+u)*r-(b-l)*t)/(r*(r+t)) := by
  have : 0 < r+t := by positivity
  field_simp
  ring

theorem slope (x y z q r s : ℝ) :
    z*s-2*y*r+x*q = (z-2*y+x)*r + (z-y)*(s-r) +
      (y-x)*(r-q) + y*(s-2*r+q) := by ring

theorem account (x y z q r s D : ℝ)
    (a : 0 ≤ y-x) (b : y-x ≤ D) (c : 0 ≤ z-y) (d : z-y ≤ D)
    (e : 0 ≤ y) (f : 0 ≤ r) (g : s ≤ r) (h : r ≤ q) (i : 0 ≤ s-2*r+q) :
    |z*s-2*y*r+x*q| ≤ |z-2*y+x| * r + D*(q-s) + y*(s-2*r+q) := by
  rw [slope, abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (neg_le_abs (z-2*y+x)) f,
      mul_le_mul_of_nonneg_right d (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr h), mul_nonneg e i]
  · nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (z-2*y+x)) f,
      mul_nonneg c (sub_nonneg.mpr g), mul_nonneg a (sub_nonneg.mpr h),
      mul_nonneg (a.trans b) (sub_nonneg.mpr (g.trans h))]

theorem abel (q : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range m, ((i:ℝ)+1)*(q i-2*q (i+1)+q (i+2)) =
      q 0-q m- (m:ℝ)*(q m-q (m+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem convexProduct (a b c x y z : ℝ) (p : 0 ≤ b) (h : 0 ≤ y)
    (ab : b ≤ a) (bc : c ≤ b) (xy : y ≤ x) (yz : z ≤ y)
    (f : 0 ≤ a-2*b+c) (g : 0 ≤ x-2*y+z) :
    0 ≤ a*x-2*b*y+c*z := by
  nlinarith [mul_nonneg p g, mul_nonneg h f,
    mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr xy),
    mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr yz)]

theorem translate (f : ℤ → ℝ) (r : ℤ) (j : ℕ) :
    ∑ a ∈ range j, ∑ b ∈ range j,
      ((f (r+a+b+1+1)-f (r+a+b+1))-(f (r+a+b+1)-f (r+a+b))) =
        f (r+j+j)-2*f (r+j)+f r := by
  have step (x : ℤ) :
      ∑ i ∈ range j, (f (x+i+1)-f (x+i)) = f (x+j)-f x := by
    simpa [add_assoc] using sum_range_sub (fun i : ℕ => f (x+i)) j
  have inner (a : ℕ) :
      ∑ b ∈ range j, ((f (r+a+b+1+1)-f (r+a+b+1))-(f (r+a+b+1)-f (r+a+b))) =
      (f (r+j+a+1)-f (r+j+a))-(f (r+a+1)-f (r+a)) := by
    simpa [add_assoc, add_comm, add_left_comm] using
      sum_range_sub (fun i : ℕ => f (r+a+i+1)-f (r+a+i)) j
  simp_rw [inner]
  rw [sum_sub_distrib, step, step]
  ring

theorem inverseSquare (t : ℝ) (h : 1 ≤ t) :
    1/(t+1)^2 ≤ 1/t-1/(t+1) := by
  have p : 0 < t := by linarith
  have q : 0 < t+1 := by linarith
  field_simp
  nlinarith

theorem linear (H X L : ℝ) (h : 0 ≤ H) (x : 0 < X) (l : 0 < L)
    (b : H*L ≤ X) : H^2*L^3/X^2 ≤ L := by
  rw [div_le_iff₀ (by positivity : 0 < X^2)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg h l.le) b 2) l.le]

theorem phase (a b r s j : ℝ) :
    a*(r+j) + b*(s+j) = a*r+b*s+(a+b)*j := by ring
end DiagStrip
#print axioms DiagStrip.numerator
#print axioms DiagStrip.branch
#print axioms DiagStrip.slope
#print axioms DiagStrip.account
#print axioms DiagStrip.abel
#print axioms DiagStrip.convexProduct
#print axioms DiagStrip.translate
#print axioms DiagStrip.inverseSquare
#print axioms DiagStrip.linear
#print axioms DiagStrip.phase
