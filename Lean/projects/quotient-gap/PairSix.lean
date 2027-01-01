import Mathlib
namespace PairSix

def bit (a : Bool) : ℤ := if a then 1 else 0

theorem single : ∀ a b c : Bool,
    bit (a && b && !c) + bit (b && c && !a) + bit (c && a && !b) =
    bit a * bit b + bit b * bit c + bit c * bit a - 3 * bit (a && b && c) := by decide

theorem classes : ∀ a b e f : Bool,
    bit (a || f) * bit (b || e) =
    (bit a + bit f)*(bit b + bit e) - bit a*bit f*(bit b+bit e) -
    bit b*bit e*(bit a+bit f) + bit a*bit f*bit b*bit e := by decide

theorem invert (D F0 F1 F2 F3 P : ℝ) (h : D = F0+F1+F2+F3)
    (k : 3*P = F1+2*F2+3*F3) : F3 = 3*P-2*D+2*F0+F1 := by linarith

theorem wedge (g d : ℤ) :
    g*(g^2-d) - (g^3-(3*d-2)*g) = 2*(d-1)*g := by ring

theorem path (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2*|x*y| ≤ x^2+y^2 ∧ a*b^2+b*a^2 ≤ a^3+b^3 := by
  rw [abs_mul]
  constructor
  · nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  · nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]

theorem child (H X p : ℝ) (hp : 0 < p) (h : H^3 ≤ X^2) (k : H ≤ p^2)
    (l : 0 ≤ H) (hx : 0 < X) : (H/p)^2 ≤ X/p := by
  rw [div_pow, div_le_div_iff₀ (by positivity) hp]
  have t : H^2 ≤ X*p := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h l, mul_le_mul_of_nonneg_left k (sq_nonneg X)]
  nlinarith [mul_le_mul_of_nonneg_right t hp.le]

theorem margin : Real.log (6/5) < 183/1000 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 6/5)]
  apply lt_of_lt_of_le _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 183/1000) 5)
  norm_num [Finset.sum_range_succ, Nat.factorial]

theorem lower (g : ℝ) (h : 1 ≤ g + Real.log (6/5)) :
    2467/1000000 ≤ 3*g^2 - 2 := by
  have a : 817/1000 ≤ g := by linarith [margin]
  nlinarith [sq_nonneg (g-817/1000)]

open Filter Topology
theorem exclude (g e : ℕ → ℝ) (G : ℝ) (hg : Tendsto g atTop (𝓝 G))
    (he : Tendsto e atTop (𝓝 0))
    (l : ∀ᶠ i in atTop, 1 ≤ g i + Real.log (6/5) + e i) :
    ¬ (∀ᶠ i in atTop, 3*(g i)^2 - 2 ≤ e i) := by
  intro h
  have a := ge_of_tendsto ((hg.add_const (Real.log (6/5))).add he) l
  have b := le_of_tendsto_of_tendsto (((hg.pow 2).const_mul 3).sub_const 2) he h
  linarith [lower G (by linarith)]

end PairSix

#print axioms PairSix.single
#print axioms PairSix.classes
#print axioms PairSix.invert
#print axioms PairSix.wedge
#print axioms PairSix.path
#print axioms PairSix.child
#print axioms PairSix.margin
#print axioms PairSix.lower
#print axioms PairSix.exclude
