import Mathlib

namespace Leakage24

theorem forward (b m h : ℕ → ℤ) (k : ℕ) (initial : b 0 = 0)
    (step : ∀ i < k, b (i+1) = b i + (m i - h i))
    (bit : ∀ i < k, m i - h i = 0 ∨ m i - h i = 1) :
    ∑ i ∈ Finset.range k, (2*b i + 1)*m i =
    (b k)^2 + ∑ i ∈ Finset.range k, (2*b i + 1)*h i := by
  rw [← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  have aux : ∑ i ∈ Finset.range k, ((b (i+1))^2 - (b i)^2) = (b k)^2 := by
    rw [Finset.sum_range_sub (fun i => (b i)^2) k, initial]
    ring
  rw [← aux]
  apply Finset.sum_congr rfl
  intro i hi
  have lt := Finset.mem_range.mp hi
  rw [step i lt, ← mul_sub]
  rcases bit i lt with p|p <;> rw [p] <;> ring

theorem both_orders (s : Finset ℕ) (m h f r : ℕ → ℤ) (B : ℤ)
    (counts : ∀ i ∈ s, f i + r i = B - (m i - h i))
    (indicator : ∀ i ∈ s, (m i - h i)*m i = m i - h i)
    (total : ∑ i ∈ s, (m i - h i) = B) :
    (∑ i ∈ s, (2*f i + 1)*m i) + (∑ i ∈ s, (2*r i + 1)*m i) =
      2*((∑ i ∈ s, m i) - 1)*B + 2*(∑ i ∈ s, m i) := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ s, ((2*B+2)*m i - 2*(m i - h i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      linear_combination 2*m i * counts i hi - 2 * indicator i hi
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, total]
      ring

theorem identify (M B C : ℤ) (nontrivial : M ≠ 1)
    (same : 2*(M-1)*B + 2*M = 2*(M-1)*C + 2*M) : B = C := by
  exact mul_left_cancel₀ (show 2*(M-1) ≠ 0 by omega) (add_right_cancel same)

end Leakage24

#print axioms Leakage24.forward
#print axioms Leakage24.both_orders
#print axioms Leakage24.identify
