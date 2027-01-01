import Mathlib
namespace CommonCut
open Finset
variable {ι : Type} (s : Finset ι)

theorem clip (b l u r t m : ℝ) (a : 0 < r) (c : 0 < r+t) :
    (b-l < m*r ∧ m*r ≤ b ∧ b < m*(r+t) ∧ m*(r+t) ≤ b+u) ↔
    max ((b-l)/r) (b/(r+t)) < m ∧ m ≤ min (b/r) ((b+u)/(r+t)) := by
  rw [max_lt_iff, le_min_iff, div_lt_iff₀ a, div_lt_iff₀ c, le_div_iff₀ a, le_div_iff₀ c]
  tauto

theorem tent (v w x y : ℝ) :
    max 0 (min w y - max v x) =
    max 0 (min (w-v) (w-x) - max 0 (w-y)) := by grind

theorem tailInterval (x y t : ℝ) (a : 0 < x) (b : 0 < x+t) :
    y/x - y/(x+t) = y*t/(x*(x+t)) := by
  field_simp
  ring

theorem fixedGap (m t L d k : ℕ) (u : m*t ≤ 2*L) (v : m=d^2*k)
    (p : 0 < d) : k*t ≤ 2*L / d^2 := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  rw [v] at u
  convert u using 1
  ring

theorem aggregate (t L : ℝ) (d count : ι → ℝ) (a : 0 < t)
    (b : ∀ i ∈ s, 0 < d i)
    (u : ∀ i ∈ s, count i ≤ 2*L / (t*(d i)^2)) :
    ∑ i ∈ s, t*count i ≤ 2*L*∑ i ∈ s, 1/(d i)^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have := b i hi
  refine (mul_le_mul_of_nonneg_left (u i hi) a.le).trans ?_
  apply le_of_eq
  field_simp

theorem telescope (d : ℝ) (p : 1 < d) :
    1/d^2 ≤ 1/(d-1)-1/d := by
  have h : 0 < d-1 := by linarith
  have k : 0 < d := by linarith
  field_simp
  nlinarith

theorem absolute (a f g : ι → ℝ) (h : ∀ i ∈ s, |a i| ≤ 1) :
    |(∑ i ∈ s, a i * f i) - ∑ i ∈ s, a i * g i| ≤ ∑ i ∈ s, |f i-g i| := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h i hi)

theorem densityFactor (p : ℝ) (a : 1 < p) :
    (1-1/p)/(1-1/p^2) = p/(p+1) := by
  have h : 0 < p := by linarith
  have u : 0 < p+1 := by linarith
  have v : 1-1/p^2 ≠ 0 := by
    have e : 1/p^2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
    linarith
  rw [div_eq_iff v]
  field_simp
  ring

theorem powers :
    (53:ℚ)/100 + 2/20 = 63/100 ∧
    (47:ℚ)/100 + 1/20 + 9/100 + 1/100 ≤ 63/100 ∧
    (2:ℚ)/3 + 1/20 - 9/100 < 63/100 ∧
    (63:ℚ)/100 < 16/25 ∧
    (2:ℚ)/3 + 63/200 = 589/600 := by norm_num

theorem transfer (z a b x y E : ℝ) (u : 0 ≤ z) (v : 0 ≤ a) (w : 0 ≤ b)
    (p : a*(a+z)=max 0 x) (q : b*(b+z)=max 0 y) (r : |x-y| ≤ E) :
    (a-b)^2 ≤ E := by
  have h : |max 0 x - max 0 y| ≤ E := by grind
  rw [← p, ← q] at h
  rcases le_total a b with l|l
  · nlinarith [neg_le_abs (a*(a+z)-b*(b+z)), mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*a+z by linarith)]
  · nlinarith [le_abs_self (a*(a+z)-b*(b+z)), mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2*b+z by linarith)]

theorem rank (u v : ι → ℝ) (D : ℝ) (h : ∀ i ∈ s, |u i-v i| ≤ D) :
    |(∑ i ∈ s, u i) - ∑ i ∈ s, v i| ≤ s.card * D := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum h
end CommonCut
#print axioms CommonCut.clip
#print axioms CommonCut.tent
#print axioms CommonCut.tailInterval
#print axioms CommonCut.fixedGap
#print axioms CommonCut.aggregate
#print axioms CommonCut.telescope
#print axioms CommonCut.absolute
#print axioms CommonCut.densityFactor
#print axioms CommonCut.powers
#print axioms CommonCut.transfer
#print axioms CommonCut.rank
