import LateFold

namespace SharpPhase

theorem ratio (t a w : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : a ≤ 4) (hw : 1/3 ≤ w) :
    a*t/12 ≤ w := by
  nlinarith

theorem mode (t a w b : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (ha : 0 < a) (hp : a ≤ 4) (hw : 1/3 ≤ w) (hv : w ≤ 1)
    (hl : 1-w ≤ (a*t)^2/12) (hb : |b| * (a*t) ≤ 1) :
    |b*(1-w)| ≤ w := by
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  calc
    _ ≤ |b| * ((a*t)^2/12) := mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = (|b| * (a*t))*(a*t/12) := by ring
    _ ≤ 1*(a*t/12) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ w := by simpa using ratio t a w ht.le hu hp hw

theorem tail (b w : ℝ) (hb : |b| ≤ 1) (hw : 0 ≤ w) :
    |b*w| ≤ w := by
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_left hw hb

theorem charge (m : ℕ) (r e : ℕ → ℝ) (D : ℝ)
    (hr : ∀ i < m, |r i| ≤ e i)
    (he : (∑ i ∈ Finset.range m, e i) ≤ 2*D) :
    |∑ i ∈ Finset.range m, r i| ≤ 2*D := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i hi => hr i (Finset.mem_range.mp hi)).trans he)

theorem budget (W S T D : ℝ)
    (hj : |W-S| ≤ D) (hs : |S-T| ≤ 2*D) :
    |W-T| ≤ 3*D := by
  rw [abs_le] at *
  constructor <;> linarith

theorem transfer (W S T M R E D : ℝ)
    (hj : |W-M-S| ≤ D) (hs : |S-T| ≤ 2*D) (hr : |R| ≤ E) :
    |W-(M+T-R)| ≤ 3*D+E := by
  have h := budget (W-M) S T D hj hs
  rw [abs_le] at h hr ⊢
  constructor <;> linarith

end SharpPhase
#print axioms SharpPhase.ratio
#print axioms SharpPhase.mode
#print axioms SharpPhase.tail
#print axioms SharpPhase.charge
#print axioms SharpPhase.budget
#print axioms SharpPhase.transfer
