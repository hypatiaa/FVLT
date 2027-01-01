import Mathlib
namespace PhasePair
open Finset
variable {ι : Type} (s : Finset ι)
theorem overlap (a b c d : ℝ) (ab : a ≤ b) (cd : c ≤ d) :
    max 0 (min b d - max a c) =
    max 0 (d-a) - max 0 (d-b) - max 0 (c-a) + max 0 (c-b) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem hinge (a b c : ℝ) (h : 2*b ≤ a+c) :
    0 ≤ max 0 a + max 0 c - 2*max 0 b := by
  simp only [max_def]
  split_ifs <;> linarith

theorem curvature (x h b a : ℝ) (p : 0 < x-h) (q : 0 ≤ h) (r : 0 ≤ b) :
    2*(b/x-a) ≤ (b/(x-h)-a)+(b/(x+h)-a) := by
  have hx : 0 < x := by linarith
  have hy : 0 < x+h := by linarith
  field_simp
  nlinarith [mul_nonneg r (sq_nonneg h)]

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (f i + f (i+2) - 2*f (i+1)) =
      f (n+1) - f n - (f 1 - f 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem charge (w f : ι → ℝ) (hw : ∀ i ∈ s, |w i| ≤ 1)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    |∑ i ∈ s, w i * f i| ≤ ∑ i ∈ s, f i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul, abs_of_nonneg (hf i hi)]
  exact mul_le_of_le_one_left (hf i hi) (hw i hi)

theorem signed (x a b : ℝ) :
    x - (a+b)/2 = -(a+b-2*x)/2 := by ring

theorem axes (k x y z : ℝ) :
    |k-(y+z)/2| ≤ |k-x| + (|x-y|+|x-z|)/2 := by
  have e : k-(y+z)/2 = k-x+((x-y)+(x-z))/2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

theorem multiplier (v t : ℝ) :
    (Complex.exp (Complex.I * (v+t)) + Complex.exp (Complex.I * (v-t)))/2 =
    Complex.exp (Complex.I * v) * (Real.cos t : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos,
      mul_add Complex.I, mul_sub Complex.I, Complex.exp_add, sub_eq_add_neg (Complex.I * _), Complex.exp_add]
  ring_nf

theorem budget (X L H B : ℝ) (x : 0 < X) (l : 0 < L) (h : 0 < H)
    (b : H*X/L ≤ B) (u : B ≤ 2*H*X/L) :
    B*(2*L^2/X) + 32*X*H^2/B ≤ 36*L*H := by
  have p : 0 < B := lt_of_lt_of_le (by positivity) b
  have a : B*(2*L^2/X) ≤ 4*L*H := by
    field_simp at u ⊢
    nlinarith [mul_le_mul_of_nonneg_right u l.le]
  have d : 32*X*H^2/B ≤ 32*L*H := by
    field_simp at b ⊢
    nlinarith [mul_le_mul_of_nonneg_right b h.le]
  linarith
end PhasePair
#print axioms PhasePair.overlap
#print axioms PhasePair.hinge
#print axioms PhasePair.curvature
#print axioms PhasePair.telescope
#print axioms PhasePair.charge
#print axioms PhasePair.signed
#print axioms PhasePair.axes
#print axioms PhasePair.multiplier
#print axioms PhasePair.budget
