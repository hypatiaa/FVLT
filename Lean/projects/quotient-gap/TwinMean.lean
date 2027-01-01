import Mathlib
namespace TwinMean
open Finset
variable {ι : Type} (s : Finset ι)

theorem strip (a b c d t : ℝ) (p : 0 < t) :
    t ≤ max 0 (min a b - max c d) ↔
    t+c ≤ a ∧ t+d ≤ a ∧ t+c ≤ b ∧ t+d ≤ b := by grind

theorem coordinate (a b c d e f x y t : ℝ) (p : 0 < t)
    (v : c ≤ e) (w : b ≤ d)
    (k : c-d ≤ a-b)
    (i : t ≤ max 0 (min b y - max a x))
    (j : t ≤ max 0 (min f y - max e x)) :
    t ≤ max 0 (min d y - max c x) := by
  rw [strip _ _ _ _ _ p] at i j ⊢
  grind

theorem primitive (g : ι → ℝ) (v : ι → ℝ) (p : ∀ i ∈ s, |v i| ≤ 1) :
    |∑ i ∈ s, g i * v i| ≤ ∑ i ∈ s, |g i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (p i hi)

theorem steps (f : ℕ → ℝ) (n : ℕ) :
    |f n - f 0| ≤ ∑ i ∈ range n, |f (i+1)-f i| := by
  rw [← sum_range_sub f n]
  exact abs_sum_le_sum_abs _ _

theorem shiftCost (R q L H : ℝ) (r : 0 < R) (p : 0 < q) :
    (R/q) * (H * (2*L/R)) = 2*L*H/q := by field_simp

theorem averagePair (a b : ι → ℝ) (H : ℝ) :
    ((∑ i ∈ s, a i)/H)*((∑ j ∈ s, b j)/H) =
    (∑ i ∈ s, ∑ j ∈ s, a i*b j)/H^2 := by
  rw [div_mul_div_comm, sq, sum_mul]
  simp_rw [mul_sum]

theorem bilinear (K : ι → ι → ℝ) (x : ι → ℝ) (D : ℝ)
    (r : ∀ i ∈ s, ∑ j ∈ s, |K i j| ≤ D)
    (c : ∀ j ∈ s, ∑ i ∈ s, |K i j| ≤ D) :
    |∑ i ∈ s, ∑ j ∈ s, K i j * x i * x j| ≤ D * ∑ i ∈ s, x i ^ 2 := by
  have h : ∀ i j, |K i j * x i * x j| ≤
      (|K i j| * x i ^ 2 + |K i j| * x j ^ 2)/2 := by
    intro i j
    rw [abs_mul, abs_mul]
    have p := mul_nonneg (abs_nonneg (K i j)) (sq_nonneg (|x i|-|x j|))
    rw [sub_sq,sq_abs,sq_abs] at p
    nlinarith
  have row : (∑ i ∈ s, ∑ j ∈ s, |K i j| * x i ^ 2) ≤ D * ∑ i ∈ s, x i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (r i hi) (sq_nonneg _)
  have col : (∑ i ∈ s, ∑ j ∈ s, |K i j| * x j ^ 2) ≤ D * ∑ i ∈ s, x i ^ 2 := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro j hj
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (c j hj) (sq_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j))
  simp only [← sum_div, sum_add_distrib]
  linarith

theorem sparseTail (v : ι → ℝ) (B : ℝ) (h : ∀ i ∈ s, |v i| ≤ B) :
    ∑ i ∈ s, (v i)^2 ≤ B * ∑ i ∈ s, |v i| := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  simpa [← sq] using mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg (v i))

theorem splitEnergy (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]

theorem normalization (R H a E : ℝ) (p : 0 < a) (u : 0 < H) :
    a*(R/a)*(H/a)^2*E/H^2 = R*E/a^2 := by field_simp

theorem margins (p : ℚ) (h : 73/1000 ≤ p) (u : p ≤ 80/1000) :
    (503:ℚ)/1000+2*p ≤ 663/1000 ∧
    497/1000+p+84/1000+2/1000 ≤ 663/1000 ∧
    2/3+p-84/1000 < 663/1000 ∧
    2/3+33/100 < 1 ∧
    1+p-336/1000 < 665/1000+p ∧
    2/5 < p+33/100-2/1000 ∧
    (p+337/1000)*(17/100) < p-3/1000 ∧
    (857:ℚ)^6 / 1000^6 < 2/5 := by
  repeat' apply And.intro
  all_goals norm_num1
  all_goals linarith
end TwinMean
#print axioms TwinMean.strip
#print axioms TwinMean.coordinate
#print axioms TwinMean.primitive
#print axioms TwinMean.steps
#print axioms TwinMean.shiftCost
#print axioms TwinMean.averagePair
#print axioms TwinMean.bilinear
#print axioms TwinMean.sparseTail
#print axioms TwinMean.splitEnergy
#print axioms TwinMean.normalization
#print axioms TwinMean.margins
