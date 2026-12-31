import OneProduct
open Finset
namespace PrimeTrace

theorem numerator (r c d : ℝ) (hr : 3 / 2 ≤ r)
    (hc : c ≤ -(1 / 2)) (hd : d ≤ 1) :
    4 - 4*r + (7/2)*c + d/2 ≤ -3 := by
  linarith

theorem trace (s : Finset ℕ) (k x y : ℕ → ℕ → ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ s, x i j + y i j = k i j) :
    (∑ i ∈ s, ∑ j ∈ s, x i j) + (∑ i ∈ s, ∑ j ∈ s, y i j) =
      ∑ i ∈ s, ∑ j ∈ s, k i j := by
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i hi j hj

theorem weighted (s : Finset ℕ) (p x y : ℕ → ℝ) (E : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hs : ∑ i ∈ s, p i = 1)
    (ht : ∀ i ∈ s, x i + y i ≤ -E) :
    (∑ i ∈ s, p i * x i) ≤ -E/2 ∨ (∑ i ∈ s, p i * y i) ≤ -E/2 := by
  have h : (∑ i ∈ s, p i * x i) + (∑ i ∈ s, p i * y i) ≤ -E := by
    rw [← sum_add_distrib]
    calc
      _ ≤ ∑ i ∈ s, p i * (-E) := by
        refine sum_le_sum fun i hi => ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (ht i hi) (hp i hi)
      _ = -E := by rw [← sum_mul, hs, one_mul]
  by_contra! hn
  linarith

theorem polarization (a b c d : ℝ) :
    ((a-b)/2)*((c-d)/2) = (a*c - a*d - b*c + b*d)/4 := by ring
end PrimeTrace
#print axioms PrimeTrace.numerator
#print axioms PrimeTrace.trace
#print axioms PrimeTrace.weighted
#print axioms PrimeTrace.polarization
