import PulseJoint
open Finset GramLift
namespace Pulse
noncomputable section
variable (n : ℕ) {h : ℝ}

theorem bandTotal (hh : 0 < h) :
    |∑ i ∈ band n 1, f i| ≤ mass n (pulse n h) + h := by
  have r : |∑ i ∈ band n 1, err n h i| ≤ h := by
    simp only [band,Nat.div_one,err]
    by_cases hn : n ≤ top n
    · rw [telescope _ _ _ hn,reset,sub_zero]
      exact (bound n hh _).le
    · simp [Ioc_eq_empty_of_le (by omega : top n ≤ n),hh.le]
  have z : (∑ i ∈ band n 1, f i) =
      (∑ i ∈ band n 1, pulse n h i) + ∑ i ∈ band n 1, err n h i := by
    simp [pulse,sum_sub_distrib]
  rw [z]
  exact (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) r)

theorem amplitude (hh : 0 < h) (i : ℕ) (hi : i ∈ band n 1) :
    |pulse n h i| ≤ h + 1 := by
  have hk : n < i := by simpa [band] using (mem_Ioc.mp hi).1
  linarith [(step n h i hk).1,bound n hh (i-1),abs_nonneg (remn n h i),GramLift.unit i]

def count (n : ℕ) (h : ℝ) := ((band n 1).filter fun i => pulse n h i ≠ 0).card

theorem massCount (hh : 0 < h) :
    mass n (pulse n h) ≤ count n h * (h+1) := by
  unfold mass count
  rw [← nsmul_eq_mul,← sum_const]
  rw [← sum_subset (filter_subset (fun i => pulse n h i ≠ 0) (band n 1))
      (show ∀ i ∈ band n 1, i ∉ (band n 1).filter (fun j => pulse n h j ≠ 0) →
        |pulse n h i| = 0 by
         intro i hi ht
         simp [hi] at ht
         simp [ht])]
  exact sum_le_sum fun i hi => amplitude n hh i (mem_filter.mp hi).1

theorem saving (hh : 1 ≤ h) {C : ℝ} (_hc : 0 ≤ C)
    (small : (count n h:ℝ)*h^2 ≤ C*n) (size : (n:ℝ) ≤ h^3) :
    |H n 1 1| ≤ (8+8*C^2)*h*n := by
  have hp : 0 < h := by linarith
  have m : mass n (pulse n h) ≤ 2*C*n/h := by
    rw [le_div_iff₀ hp]
    apply (mul_le_mul_of_nonneg_right (massCount n hp) hp.le).trans
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (count n h))
      (mul_nonneg (sub_nonneg.mpr hh) hp.le)]
  apply (countTransfer n hp m).trans
  rw [div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left size (show 0 ≤ C^2*(n:ℝ) by positivity)]
end
#print axioms bandTotal
#print axioms amplitude
#print axioms massCount
#print axioms saving
end Pulse
