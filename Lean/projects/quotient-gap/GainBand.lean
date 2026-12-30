import SuccessiveClock

namespace GainBand

theorem spacing (H i j t u : ℤ) (hi : 0 ≤ i) (hj : j < H)
    (ht' : t < 3*H) (hu : 0 ≤ u) :
    1+j+t < 4*H+1+i+u := by omega

theorem collision (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  nlinarith [sq_nonneg (x-y)]

theorem center {α : Type} (I : Finset α) (v : α → ℝ) (m : ℝ)
    (h : ∑ i ∈ I, v i = I.card*m) :
    (∑ i ∈ I, (v i-m)^2) ≤ ∑ i ∈ I, (v i)^2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, h]
  nlinarith [show 0 ≤ (I.card : ℝ)*m^2 by positivity]

theorem zeroMean {α β : Type} (I : Finset α) (T : Finset β)
    (v : α → ℝ) (b : β → α → ℝ) (h : ∀ i ∈ I, ∑ t ∈ T, b t i = 0) :
    (∑ t ∈ T, ∑ i ∈ I, v i * b t i) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i hi => by rw [← Finset.mul_sum, h i hi, mul_zero]

theorem selectShift {α : Type} (T : Finset α) (hne : T.Nonempty)
    (c : α → ℝ) (hs : ∑ t ∈ T, c t = 0) : ∃ t ∈ T, c t ≤ 0 := by
  by_contra! h
  exact (ne_of_gt (Finset.sum_pos h hne)) hs

theorem grow {α : Type} (I : Finset α) (x y : α → ℝ) (b : ℝ)
    (cross : (∑ i ∈ I, x i*y i) ≤ 0) (cost : (∑ i ∈ I, (y i)^2) ≤ b) :
    (∑ i ∈ I, (x i+y i)^2) ≤ (∑ i ∈ I, (x i)^2)+b := by
  simp only [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

theorem linear (d E A N D n : ℝ) (hd : 0 ≤ d) (hn : 0 < N)
    (cap : D ≤ N) (scale : d^2 ≤ 9*n) (energy : N*E ≤ 2*D*d)
    (amp : |A| ≤ d*E) : |A| ≤ 18*n := by
  have h : E ≤ 2*d := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith [mul_le_mul_of_nonneg_right cap hd]
  nlinarith [mul_le_mul_of_nonneg_left h hd]

theorem gainCost (a e d : ℝ) (he : 0 < e) (h : |a| ≤ d*e) :
    a^2/e ≤ d^2*e := by
  rw [div_le_iff₀ he]
  nlinarith [sq_le_sq' ((abs_le.mp h).1) ((abs_le.mp h).2)]

theorem transfer (W core band n B : ℝ) (h : W = core+band)
    (ha : |band| ≤ 18*n) (hb : |core| ≤ B) : |W| ≤ B+18*n := by
  exact OrientedClock.lift W core band (9*n) B h (by linarith) hb |>.trans (by linarith)

end GainBand
#print axioms GainBand.spacing
#print axioms GainBand.collision
#print axioms GainBand.center
#print axioms GainBand.zeroMean
#print axioms GainBand.selectShift
#print axioms GainBand.grow
#print axioms GainBand.linear
#print axioms GainBand.gainCost
#print axioms GainBand.transfer
