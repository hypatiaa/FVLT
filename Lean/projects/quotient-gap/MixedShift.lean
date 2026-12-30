import RemovedBand

namespace MixedShift

theorem window (a b u v t : ℝ) (hu : |u-a| ≤ t) (hv : |v-b| ≤ t) :
    |(v-u)-(b-a)| ≤ 2*t := by
  rw [abs_le] at *
  constructor <;> linarith

theorem meanError (H : ℕ) (hp : 0 < H) (e : ℕ → ℝ) (m : ℝ)
    (he : ∀ t ∈ Finset.range H, |e t| ≤ 4*m*t) :
    |(∑ t ∈ Finset.range H, e t)/(H:ℝ)| ≤ 2*m*((H:ℝ)-1) := by
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < H), div_le_iff₀ (by positivity)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum he).trans
  rw [← Finset.mul_sum]
  have h : 2*(∑ t ∈ Finset.range H, (t:ℝ)) = (H:ℝ)*((H:ℝ)-1) := by
    clear he hp
    induction H with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      nlinarith
  rw [show 4*m = 2*m*2 by ring, mul_assoc, h]
  exact le_of_eq (by ring)

theorem overlap {ι : Type} (I : Finset ι) (d a : ι → ℝ)
    (h : ∀ i ∈ I, |d i| ≤ 8) :
    |∑ i ∈ I, d i*a i| ≤ 8*(∑ i ∈ I, |a i|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)

theorem smooth {ι : Type} (I : Finset ι) (d a : ι → ℝ)
    (T H m : ℝ) (h : ∀ i ∈ I, |d i| ≤ 8)
    (he : |T - ∑ i ∈ I, d i*a i| ≤ 2*m*(H-1)) :
    |T| ≤ 8*(∑ i ∈ I, |a i|)+2*m*(H-1) := by
  have b := overlap I d a h
  rw [abs_le] at *
  constructor <;> linarith

theorem exceptional (x y δ L : ℝ) (h : |x-y| ≤ δ) (hy : |y| ≤ L) :
    |x| ≤ δ+L := by
  rw [abs_le] at *
  constructor <;> linarith

theorem sumWidths {ι : Type} (I : Finset ι) (T A E : ι → ℝ)
    (h : ∀ i ∈ I, |T i| ≤ 8*A i+E i) :
    |∑ i ∈ I, T i| ≤ 8*(∑ i ∈ I, A i)+∑ i ∈ I, E i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum h

theorem transfer (G F X R n B : ℝ) (hf : F = G+2*X+R)
    (hr : |R| ≤ 96*n) (hb : |X+R| ≤ B) : |G-F| ≤ 2*B+96*n := by
  rw [RemovedBand.expand G F X R hf]
  rw [abs_le] at *
  constructor <;> linarith

end MixedShift
#print axioms MixedShift.window
#print axioms MixedShift.meanError
#print axioms MixedShift.overlap
#print axioms MixedShift.smooth
#print axioms MixedShift.exceptional
#print axioms MixedShift.sumWidths
#print axioms MixedShift.transfer
