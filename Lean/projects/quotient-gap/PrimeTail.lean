import OccupancyBand

namespace PrimeTail

theorem allPeriods (c : ℕ → ℝ) (u S : ℝ) (k : ℕ)
    (base : |c 0| ≤ u) (step : ∀ j, |c (j+1)| ≤ u*2^j)
    (fit : u*2^k ≤ S) : ∑ j ∈ Finset.range (k+1), |c j| ≤ S := by
  exact (OccupancyBand.ladder c u base step k).trans fit

theorem taper (a p s T n : ℝ) (hT : 0 < T) (ha : a*T^2 ≤ p^2)
    (hl : 0 ≤ p*s) (hu : p*s ≤ 2*n) : a*s^2 ≤ 4*(n/T)^2 := by
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hT)]
  calc
    _ = (a*T^2)*s^2 := by ring
    _ ≤ p^2*s^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = (p*s)^2 := by ring
    _ ≤ (2*n)^2 := pow_le_pow_left₀ hl hu 2
    _ = _ := by ring

theorem geometric (c : ℕ → ℝ) (u : ℝ) (k : ℕ)
    (h : ∀ i, c i ≤ u/2^i) :
    ∑ i ∈ Finset.range k, c i ≤ 2*u - 2*u/2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have t := h k
    rw [← div_div]
    rw [mul_div_assoc] at ih ⊢
    linarith

theorem budget (small large A n : ℝ) (hs : small ≤ A*n)
    (hl : large ≤ 4*A*n) : small+large ≤ 5*A*n := by linarith

theorem pairFloor (x : ℝ) (hx : x = 0 ∨ x = 1) :
    1/3 ≤ |x-1/3| := by
  rcases hx with rfl | rfl <;> norm_num

theorem witness {α : Type} (I : Finset α) (x : α → ℝ)
    (h : ∀ i ∈ I, x i = 0 ∨ x i = 1) :
    (I.card : ℝ)/3 ≤ ∑ i ∈ I, |x i-1/3| := by
  calc
    _ = ∑ _i ∈ I, (1/3 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum fun i hi => pairFloor (x i) (h i hi)

theorem combine (W rem fee B D : ℝ) (h : W = rem+fee)
    (hf : |fee| ≤ D) (hr : |rem| ≤ B) : |W| ≤ B+D := by
  exact OccupancyBand.restore W rem fee D B h hf hr

end PrimeTail
#print axioms PrimeTail.allPeriods
#print axioms PrimeTail.taper
#print axioms PrimeTail.geometric
#print axioms PrimeTail.budget
#print axioms PrimeTail.pairFloor
#print axioms PrimeTail.witness
#print axioms PrimeTail.combine
