import PrimeDescent

namespace OccupancyBand

theorem split (a b z : ℝ) (h : |a-b| ≤ z) :
    |a-(a+b)/2| ≤ z/2 := by
  rw [show a-(a+b)/2 = (a-b)/2 by ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem ladder (c : ℕ → ℝ) (u : ℝ) (base : |c 0| ≤ u)
    (step : ∀ j, |c (j+1)| ≤ u*2^j) (k : ℕ) :
    ∑ j ∈ Finset.range (k+1), |c j| ≤ u*2^k := by
  induction k with
  | zero => simpa using base
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [step k]

theorem block (c : ℕ → ℝ) (s N : ℝ) (h : 0 < N) (hs : 0 ≤ s)
    (base : |c 0| ≤ 3*s^2/N)
    (step : ∀ j, |c (j+1)| ≤ 3*s^2/N*2^j) (k : ℕ)
    (fit : 3*2^k*s ≤ N) :
    ∑ j ∈ Finset.range (k+1), |c j| ≤ s := by
  apply (ladder c _ base step k).trans
  rw [div_mul_eq_mul_div, div_le_iff₀ h]
  nlinarith [mul_le_mul_of_nonneg_right fit hs]

theorem aggregate {α : Type} (I : Finset α) (cost size : α → ℝ) (D : ℝ)
    (hp : ∀ i ∈ I, |cost i| ≤ size i) (hs : ∑ i ∈ I, size i ≤ D) :
    |∑ i ∈ I, cost i| ≤ D := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hp).trans hs)

theorem primeFit (p s n N : ℝ) (h : p*s ≤ 2*n)
    (big : 2*n ≤ N) (hs : 0 ≤ s) (d : ℝ) (hd : d ≤ p) :
    d*s ≤ N := by
  exact (mul_le_mul_of_nonneg_right hd hs).trans (h.trans big)

theorem restore (W R A D B : ℝ) (h : W = R+A)
    (ha : |A| ≤ D) (hr : |R| ≤ B) : |W| ≤ B+D := by
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add hr ha)

end OccupancyBand
#print axioms OccupancyBand.split
#print axioms OccupancyBand.ladder
#print axioms OccupancyBand.block
#print axioms OccupancyBand.aggregate
#print axioms OccupancyBand.primeFit
#print axioms OccupancyBand.restore
