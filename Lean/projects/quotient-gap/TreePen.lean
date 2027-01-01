import Mathlib
namespace TreePen
open Finset
variable {ι : Type}

theorem signedPair (a b : ℂ) :
    4 * max 0 (-(a * (star b)).re) ≤ ‖a-b‖^2 := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4), mul_zero]
  refine max_le (sq_nonneg _) ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (a.re+b.re), sq_nonneg (a.im+b.im)]

theorem split (a b : ℂ) (L : ℝ) (h : 0 < L) :
    ‖a+b‖^2/(2*L) + 2*max 0 (-(a*(star b)).re)/L ≤ ‖a‖^2/L+‖b‖^2/L := by
  have e : ‖a+b‖^2+‖a-b‖^2=2*‖a‖^2+2*‖b‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, Complex.add_re, Complex.add_im]
    ring
  field_simp
  linarith [signedPair a b]

theorem level (s : Finset ι) (a b : ι → ℂ) (L : ℝ) (h : 0 < L) :
    (∑ i ∈ s, ‖a i+b i‖^2/(2*L)) +
      (∑ i ∈ s, 2*max 0 (-(a i*(star (b i))).re)/L) ≤
      ∑ i ∈ s, (‖a i‖^2/L+‖b i‖^2/L) := by
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => split (a i) (b i) L h

theorem tree (E D : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, E k + D k ≤ E (k+1)) :
    E 0 + ∑ k ∈ range n, D k ≤ E n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem leaf (a b : ℂ) (J : ℝ) (h : ‖a-b‖ ≤ J) :
    ‖a‖^2 ≤ 2*‖b‖^2 + 2*J^2 := by
  have p : ‖a‖ ≤ J+‖b‖ := by linarith [norm_sub_norm_le a b]
  nlinarith [sq_nonneg (J-‖b‖), norm_nonneg a]

theorem reversal (a b : ℝ) :
    ((|a|+|b|-|a+b|)/2)^2 ≤ max 0 (-(a*b)) := by
  have t := mul_nonneg (sub_nonneg.mpr (abs_add_le a b)) (abs_nonneg (a+b))
  have m : |a*b| - a*b ≤ 2 * max 0 (-(a*b)) := by
    rw [abs_eq_max_neg]
    rcases le_total 0 (a*b) with h|h
    · rw [max_eq_left (by linarith : -(a*b) ≤ a*b), max_eq_left (by linarith : -(a*b) ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : a*b ≤ -(a*b)), max_eq_right (by linarith : 0 ≤ -(a*b))]
      linarith
  rw [abs_mul] at m
  nlinarith [sq_abs a, sq_abs b, sq_abs (a+b)]

theorem weighted (s : Finset ι) (x d : ι → ℝ) (h : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, x i)^2 ≤ (∑ i ∈ s, 1/d i) * ∑ i ∈ s, d i*(x i)^2 := by
  let a := fun i => 1/Real.sqrt (d i)
  let b := fun i => Real.sqrt (d i)*x i
  have u : ∑ i ∈ s, a i*b i = ∑ i ∈ s, x i := by
    refine sum_congr rfl fun i hi => ?_
    have p := Real.sqrt_pos.mpr (h i hi)
    dsimp [a,b]
    field_simp
  have v : ∑ i ∈ s, (a i)^2 = ∑ i ∈ s, 1/d i := by
    refine sum_congr rfl fun i hi => ?_
    simp [a,Real.sq_sqrt (h i hi).le]
  have z : ∑ i ∈ s, (b i)^2 = ∑ i ∈ s, d i*(x i)^2 := by
    refine sum_congr rfl fun i hi => ?_
    simp [b,mul_pow,Real.sq_sqrt (h i hi).le]
  rw [← u, ← v, ← z]
  exact sum_mul_sq_le_sq_mul_sq s a b

theorem top (s : Finset ι) (d : ι → ℝ) (K : ℝ) (h : (s.card : ℝ) ≤ K) :
    (∑ i ∈ s, d i)^2 ≤ K * ∑ i ∈ s, (d i)^2 := by
  have q := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) d
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at q
  exact q.trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem rankCharge (B K H L w D : ℝ) (p : 0 < L) (q : 0 < K)
    (r : 0 < H) (u : 0 ≤ w) (a : w*L ≤ H) (b : B^2 ≤ K*D) :
    w*B^2/(K*H) ≤ D/L := by
  have e := mul_le_mul_of_nonneg_left b (mul_nonneg u p.le)
  have z : 0 ≤ K*D := (sq_nonneg B).trans b
  rw [div_le_div_iff₀ (by positivity) p]
  nlinarith [mul_le_mul_of_nonneg_left a z]

theorem tailStep (w : ℝ) (p : 0 < w) :
    1/w+1/w+1/w+1/w+8/(2*w)=8/w := by field_simp; ring

theorem margin : (17:ℚ)/100 < 1/5 ∧ 2*(1/5:ℚ)-2/3 < -1/4 := by norm_num
end TreePen
#print axioms TreePen.signedPair
#print axioms TreePen.split
#print axioms TreePen.level
#print axioms TreePen.tree
#print axioms TreePen.leaf
#print axioms TreePen.reversal
#print axioms TreePen.weighted
#print axioms TreePen.top
#print axioms TreePen.rankCharge
#print axioms TreePen.tailStep
#print axioms TreePen.margin
