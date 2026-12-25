import Tables
open Finset
namespace WindCap.Gram
open WindCap.Family
variable {n : ℕ} (a b c : Blocks n)
theorem pooled :
  6 * W a b c ≤ 10 * W a 0 0 + 15 * W 0 b c := by
    unfold W
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have le : (∑ j, |signed a b c i j|) ≤
        (∑ j, |signed a 0 0 i j|) + ∑ j, |signed 0 b c i j| := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro j _
      simpa [signed, add_assoc] using abs_add_le (a i j) (b i j + c i j)
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) le 2) (by decide : (0 : ℤ) ≤ 6)).trans
    nlinarith [sq_nonneg (2 * (∑ j, |signed a 0 0 i j|) - 3 * ∑ j, |signed 0 b c i j|)]
theorem payPool (x : ℤ) (h : 10 * W a 0 0 + 15 * W 0 b c ≤ 6 * x) :
    (∑ i, (total a i + total b i + total c i)^2) ≤ x := by
  have hw : W a b c ≤ x := by have := pooled a b c; omega
  apply positiveBudget
  exact (sum_le_sum fun j _ => sum_le_sum fun k _ =>
    merge a b c (by decide : 0 < 36) j k).trans
    ((widthTransfer a b c (by decide : 0 < 36) (dvd_refl 36)).trans hw)
#print axioms pooled
#print axioms payPool
end WindCap.Gram
