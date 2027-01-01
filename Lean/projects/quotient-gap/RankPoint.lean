import Mathlib
namespace RankPoint
open Finset

theorem clip (d L U A : ℝ) (p : 0 ≤ A) (l : 0 ≤ L)
    (h : d ≤ L) (e : d ≤ L*A+U) : d ≤ L*A+min L U := by
  rw [add_min]
  exact le_min (by linarith [mul_nonneg l p]) e

theorem square (x a b : ℝ) (p : 0 ≤ x) (u : x ≤ a+b) :
    x^2 ≤ 2*a^2+2*b^2 := by
  nlinarith [sq_nonneg (a-b)]

theorem rank (B K a b : ℝ) (h : 0 ≤ B) (u : B ≤ K*(a+b)) :
    B^2 ≤ 2*K^2*(a^2+b^2) := by
  rw [mul_add] at u
  nlinarith [square B (K*a) (K*b) h u]

theorem coarse (x : ℝ) (h : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ range n, (2:ℝ)^i*x ≤ (2:ℝ)^n*x := by
  have e : ∑ i ∈ range n, (2:ℝ)^i*x = (2:ℝ)^n*x-x := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  linarith

theorem fine (x : ℝ) (p : 0 ≤ x) (n : ℕ) :
    ∑ i ∈ range n, (1/128:ℝ)^i*x ≤ 2*x := by
  have e : 127*(∑ i ∈ range n, (1/128:ℝ)^i*x) =
      128*x-128*(1/128:ℝ)^n*x := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  linarith [show 0 ≤ 128*(1/128:ℝ)^n*x by positivity]

theorem ratio (w L : ℝ) : (2*w)*(L/16)^2=w*L^2/128 := by ring

theorem scale (B H U : ℝ) (u : 0 < U) (b : B^4 * U ≤ 16*H) :
    (B*U^2)^4 ≤ 16*H*U^7 := by
  nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ U^7 by positivity)]

theorem exponents :
    (7:ℚ)/12+1/150=59/100 ∧
    (1:ℚ)/3-3/4*(2/3)+7/4*(59/100)=1039/1200 ∧
    (1039:ℚ)/1200 < 1 := by norm_num

theorem envelope (z d : ℝ) (h : 0 ≤ z) (a : z ≤ 5+d) :
    z^2 ≤ 50+2*d^2 := by
  nlinarith [square z 5 d h a]

theorem force (h x y e : ℝ) (p : 4 < h) (a : |x| < h)
    (b : |y| < h) (q : |e| ≤ 4) : y-x ≠ 3*h+e := by
  rw [abs_lt] at a b
  rw [abs_le] at q
  intro r
  linarith

theorem distance (h W D : ℝ) (p : 0 < D) (q : 10 ≤ h)
    (u : h ≤ 5+W/D) : D*h/2 ≤ W := by
  have e : h/2 ≤ W/D := by linarith
  rw [le_div_iff₀ p] at e
  linarith

theorem density : (0:ℚ) < 1/3-1/4 := by norm_num
theorem oddFactor (n : ℝ) (p : 2 < n) :
    (n-2)/n ≤ ((n-1)/n)^2 := by
  have h : 0 < n := by linarith
  field_simp
  nlinarith

theorem goodBlocks (B D Y bad : ℝ) (d : 0 < D) (y : 0 < Y)
    (h : bad * (D/(24*Y)) ≤ B) : bad ≤ 24*Y*B/D := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [le_div_iff₀ d]
  linarith

theorem sibling (a b x : ℤ) (h : a*a=1) (g : b*b=1) :
    a*(a*x)=b*(b*x) := by rw [← mul_assoc, h, ← mul_assoc b, g]

theorem cutMargin : (1:ℚ)/4 < 1/2 ∧ 2*(1/100:ℚ)<34/100 ∧
    (1:ℚ)/3 < 59/100 := by norm_num
end RankPoint
#print axioms RankPoint.clip
#print axioms RankPoint.square
#print axioms RankPoint.rank
#print axioms RankPoint.coarse
#print axioms RankPoint.fine
#print axioms RankPoint.ratio
#print axioms RankPoint.scale
#print axioms RankPoint.exponents
#print axioms RankPoint.envelope
#print axioms RankPoint.force
#print axioms RankPoint.distance
#print axioms RankPoint.density
#print axioms RankPoint.oddFactor
#print axioms RankPoint.goodBlocks
#print axioms RankPoint.sibling
#print axioms RankPoint.cutMargin
