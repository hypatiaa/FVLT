import RankTail

namespace CutFlow

theorem cut (a b : ℝ) :
    |a-b| + 2*min a b = a+b := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  ring

theorem discount (m : ℕ) (a b : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, |a i-b i|) +
      2*(∑ i ∈ Finset.range m, min (a i) (b i)) =
      ∑ i ∈ Finset.range m, (a i+b i) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cut _ _

theorem parts (m : ℕ) (p r : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, (p (i+1)-p i)*r i) +
      (∑ i ∈ Finset.range m, p (i+1)*(r (i+1)-r i)) =
      p m*r m - p 0*r 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linear_combination ih

theorem test (m : ℕ) (p r : ℕ → ℝ) (h0 : p 0 = 0) (hm : p m = 0)
    (hr : ∀ i < m, |r (i+1)-r i| ≤ 2) :
    |∑ i ∈ Finset.range m, (p (i+1)-p i)*r i| ≤
    2*(∑ i ∈ Finset.range m, |p (i+1)|) := by
  have t := parts m p r
  rw [hm, h0, zero_mul, zero_mul, sub_zero] at t
  rw [eq_neg_of_add_eq_zero_left t, abs_neg, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul, mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hr i (Finset.mem_range.mp hi)) (abs_nonneg _)

theorem transfer (m : ℕ) (p r a b : ℕ → ℝ) (h0 : p 0 = 0) (hm : p m = 0)
    (hr : ∀ i < m, |r (i+1)-r i| ≤ 2)
    (hp : ∀ i < m, p (i+1) = a i-b i)
    (R E : ℝ) (he : |R| ≤ E) :
    |R - 2*(∑ i ∈ Finset.range m, (p (i+1)-p i)*r i)| ≤
    E + 4*((∑ i ∈ Finset.range m, (a i+b i)) -
      2*(∑ i ∈ Finset.range m, min (a i) (b i))) := by
  have h := test m p r h0 hm hr
  have hx : (∑ i ∈ Finset.range m, |p (i+1)|) =
      ∑ i ∈ Finset.range m, |a i-b i| :=
    Finset.sum_congr rfl fun i hi => congrArg abs (hp i (Finset.mem_range.mp hi))
  rw [hx] at h
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [discount m a b]

end CutFlow
#print axioms CutFlow.cut
#print axioms CutFlow.discount
#print axioms CutFlow.parts
#print axioms CutFlow.test
#print axioms CutFlow.transfer
