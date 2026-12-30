import ProbeRank

namespace SparseStrip

theorem variation (x y n c b : ℝ) (hn : 0 < n) (hx : n ≤ x) (hy : x ≤ y)
    (h : y-x ≤ b) (hc : c ≤ 2) :
    c*n^2/x - c*n^2/y ≤ 2*b := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have h1 : c*n^2 ≤ 2*(x*y) := by
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg n),
      mul_le_mul hx (hx.trans hy) hn.le hp.le]
  have h2 := mul_le_mul h1 h (sub_nonneg.mpr hy) (by positivity)
  field_simp
  nlinarith

theorem centered {α : Type} (I : Finset α) (f : α → ℝ) :
    ∑ i ∈ I, ((I.card : ℝ)*f i - ∑ j ∈ I, f j) = 0 := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const]
  simp

theorem change {α : Type} (I : Finset α) (f : α → ℝ) (i : α) (b : ℝ)
    (h : ∀ j ∈ I, |f i - f j| ≤ b) :
    |(I.card : ℝ)*f i - ∑ j ∈ I, f j| ≤ I.card*b := by
  have t := (Finset.abs_sum_le_sum_abs (fun j => f i - f j) I).trans (Finset.sum_le_sum h)
  simpa [Finset.sum_sub_distrib] using t

theorem steer {α : Type} (I : Finset α) (hne : I.Nonempty)
    (d : α → ℝ) (r B : ℝ) (hr : |r| ≤ B) (hd : ∀ i ∈ I, |d i| ≤ B)
    (hz : ∑ i ∈ I, d i = 0) : ∃ i ∈ I, |r+d i| ≤ B := by
  by_contra! bad
  rcases le_total 0 r with pos | neg
  · have h : 0 < ∑ i ∈ I, d i := by
      apply Finset.sum_pos _ hne
      intro i hi
      have t := abs_le.mp (hd i hi)
      have s := abs_le.mp hr
      by_contra! q
      exact (bad i hi).not_ge (abs_le.mpr (by constructor <;> linarith))
    linarith
  · have h : 0 < ∑ i ∈ I, -d i := by
      apply Finset.sum_pos _ hne
      intro i hi
      have t := abs_le.mp (hd i hi)
      have s := abs_le.mp hr
      by_contra! q
      exact (bad i hi).not_ge (abs_le.mpr (by constructor <;> linarith))
    rw [Finset.sum_neg_distrib, hz] at h
    linarith

theorem greedy {α : Type} (I : Finset α) (hne : I.Nonempty)
    (d : α → ℝ) (r B : ℝ) (hr : |r| ≤ B) (hd : ∀ i ∈ I, |d i| ≤ B)
    (hz : ∑ i ∈ I, d i = 0) (a : α) (best : ∀ i ∈ I, |r+d a| ≤ |r+d i|) :
    |r+d a| ≤ B := by
  obtain ⟨i,hi,t⟩ := steer I hne d r B hr hd hz
  exact (best i hi).trans t

theorem scale (b n : ℝ) (h : b^2 ≤ n) : 2*b*(6*b) ≤ 12*n := by nlinarith

theorem recover (W Q n C : ℝ) (he : |W-Q| ≤ 12*n) (hq : |Q| ≤ C*n) :
    |W| ≤ (C+12)*n := by
  rw [add_mul]
  exact ProbeRank.restore W Q (W-Q) (12*n) (C*n) (by ring) he hq

end SparseStrip
#print axioms SparseStrip.variation
#print axioms SparseStrip.centered
#print axioms SparseStrip.change
#print axioms SparseStrip.steer
#print axioms SparseStrip.greedy
#print axioms SparseStrip.scale
#print axioms SparseStrip.recover
