import SharpPhase

namespace LowRefresh

theorem box (m : ℕ) (f w : ℕ → ℝ) (E : ℝ)
    (hw : ∀ i < m, 1/4 ≤ w i)
    (he : (∑ i ∈ Finset.range m, w i * (f i)^2) ≤ E) :
    (∑ i ∈ Finset.range m, (f i)^2) ≤ 4*E := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  nlinarith [mul_le_mul_of_nonneg_right (hw i (Finset.mem_range.mp hi)) (sq_nonneg (f i))]

theorem young (t a b : ℝ) (ht : 0 < t) :
    2*a*b ≤ a^2/t + t*b^2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_left _ ht
  field_simp
  nlinarith [sq_nonneg (a-t*b)]

theorem mode (t k K a b z : ℝ) (ht : 0 < t) (hk : k ≤ K)
    (hz : z ≤ 2*a*b + k*b^2) :
    z ≤ a^2/t + (t+K)*b^2 := by
  linarith [young t a b ht, mul_le_mul_of_nonneg_right hk (sq_nonneg b)]

theorem charge (m : ℕ) (t K A B : ℝ) (a b k z : ℕ → ℝ)
    (ht : 0 < t) (hK : 0 ≤ K)
    (hk : ∀ i < m, k i ≤ K)
    (hz : ∀ i < m, z i ≤ 2*a i*b i + k i*(b i)^2)
    (ha : (∑ i ∈ Finset.range m, (a i)^2) ≤ A)
    (hb : (∑ i ∈ Finset.range m, (b i)^2) ≤ B) :
    (∑ i ∈ Finset.range m, z i) ≤ A/t + (t+K)*B := by
  apply le_trans _ (add_le_add (div_le_div_of_nonneg_right ha ht.le)
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ t+K)))
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  exact mode _ _ _ _ _ _ ht (hk i (Finset.mem_range.mp hi)) (hz i (Finset.mem_range.mp hi))

theorem transfer (m : ℕ) (z v : ℕ → ℝ) (W M E D : ℝ)
    (hv : ∀ i < m, |v i| ≤ z i)
    (he : (∑ i ∈ Finset.range m, z i) ≤ E)
    (hw : |W-M| ≤ 3*D) :
    |W-(M+∑ i ∈ Finset.range m, v i)| ≤ 3*D + E := by
  have hh := (Finset.abs_sum_le_sum_abs v (Finset.range m)).trans
    ((Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp hi)).trans he)
  rw [abs_le] at hw hh ⊢
  constructor <;> linarith

end LowRefresh
#print axioms LowRefresh.box
#print axioms LowRefresh.young
#print axioms LowRefresh.mode
#print axioms LowRefresh.charge
#print axioms LowRefresh.transfer
