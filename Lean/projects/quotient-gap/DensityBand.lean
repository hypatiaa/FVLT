import LowRefresh

namespace DensityBand

theorem margin (a u : ℝ) (hu : 0 ≤ u) (ha : a ≤ 13/15 - 4*u) :
    (30/13)*a*(1+u) + 3*u ≤ 2*(1-2*u) := by
  nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+u by linarith)]

theorem cap (a u : ℝ) (hu : 0 ≤ u) (ha : a ≤ 13/15 - 4*u) :
    a + 1/10 ≤ 2*(1-2*u)*(49/100) := by
  linarith

theorem bin (a u d L C V : ℝ) (hu : 0 ≤ u) (ha : a ≤ 13/15 - 4*u)
    (hd : 0 ≤ d) (hl : 0 ≤ L) (hc : 0 ≤ C)
    (hc' : C ≤ Real.exp (((30/13)*a*(1+u)+u)*d*L))
    (hv : V ≤ Real.exp (-2*(1-2*u)*d*L)) :
    C*V ≤ Real.exp (-2*u*d*L) := by
  calc
    _ ≤ C * Real.exp (-2*(1-2*u)*d*L) := mul_le_mul_of_nonneg_left hv hc
    _ ≤ Real.exp (((30/13)*a*(1+u)+u)*d*L) * Real.exp (-2*(1-2*u)*d*L) :=
      mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (margin a u hu ha) hd) hl]

theorem total (m : ℕ) (x : ℕ → ℝ) (E : ℝ) (hx : ∀ i < m, x i ≤ E) :
    (∑ i ∈ Finset.range m, x i) ≤ (m:ℝ)*E := by
  simpa using (Finset.sum_le_sum (s := Finset.range m)
    (fun i hi => hx i (Finset.mem_range.mp hi)))

theorem transfer (m : ℕ) (f g e : ℕ → ℝ) (B R : ℝ)
    (h : ∀ i < m, f i ≤ 2*g i + 2*e i)
    (hg : (∑ i ∈ Finset.range m, g i) ≤ B)
    (he : (∑ i ∈ Finset.range m, e i) ≤ R) :
    (∑ i ∈ Finset.range m, f i) ≤ 2*B + 2*R := by
  have t := Finset.sum_le_sum (s := Finset.range m)
    (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at t
  linarith

end DensityBand
#print axioms DensityBand.margin
#print axioms DensityBand.cap
#print axioms DensityBand.bin
#print axioms DensityBand.total
#print axioms DensityBand.transfer
