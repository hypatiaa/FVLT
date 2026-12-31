import OneProduct
open Finset
namespace SignedReturn

theorem reciprocal (L t : ℝ) (h : L ≠ 0) (g : L-t ≠ 0) :
    1/(L-t) = 1/L + t/L^2 + t^2/(L^2*(L-t)) := by
  field_simp
  ring

theorem coefficient (s : Finset ℕ) (v t : ℕ → ℝ) (L : ℝ)
    (h : L ≠ 0) (g : ∀ i ∈ s, L-t i ≠ 0) :
    -(∑ i ∈ s, v i * (1/(L-t i))) =
    -(∑ i ∈ s, v i)/L - (∑ i ∈ s, v i * t i)/L^2 -
    (∑ i ∈ s, v i * (t i^2/(L^2*(L-t i)))) := by
  rw [neg_div, sum_div, sum_div, ← sum_neg_distrib, ← sum_neg_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [reciprocal L (t i) h (g i hi)]
  ring

theorem row (s : Finset ℕ) (x a b : ℕ → ℝ) (E : ℝ)
    (h : ∀ i ∈ s, |a i - b i| ≤ E) :
    |(∑ i ∈ s, x i * a i) - (∑ i ∈ s, x i * b i)| ≤
      (∑ i ∈ s, |x i|) * E := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem regroup (ss sr sh rr rh hh : ℝ) :
    ss + 2*sr + 2*sh + rr + 2*rh + hh =
    (ss+sh) + (hh+sh) + 2*(sr+rh) + rr := by ring
end SignedReturn
#print axioms SignedReturn.reciprocal
#print axioms SignedReturn.coefficient
#print axioms SignedReturn.row
#print axioms SignedReturn.regroup
