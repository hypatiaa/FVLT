import PrimeMoment
open Finset GramLift Pulse
namespace PrimeWalk
noncomputable section
variable (n h : ℕ)

theorem integralStep (i : ℕ) : ∃ z : ℤ, f i = (z:ℝ) := by
  unfold f
  split
  · exact ⟨_,rfl⟩
  · exact ⟨0,by simp⟩

theorem integralHeight (i : ℕ) : ∃ z : ℤ, remn n h i = (z:ℝ) := by
  induction i with
  | zero => exact ⟨0,by simp [remn]⟩
  | succ i ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := integralStep (i+1)
    rw [remn]
    split
    · exact ⟨0,by simp⟩
    · exact ⟨y+z,by simp [hy,hz]⟩

theorem hit (hh : 0 < h) {i : ℕ} (hi : n < i) (hp : pulse n h i ≠ 0) :
    |pulse n h i| = (h:ℝ) := by
  have hpos : 0 < (h:ℝ) := by positivity
  obtain ⟨z,hz⟩ := integralHeight n h (i-1)
  have small := bound n hpos (i-1)
  rw [hz,← Int.cast_abs] at small
  have ht : |z| < (h:ℤ) := by exact_mod_cast small
  have h1 : |remn n h (i-1)| + 1 ≤ (h:ℝ) := by
    rw [hz,← Int.cast_abs]
    exact_mod_cast (show |z| + 1 ≤ (h:ℤ) by omega)
  exact le_antisymm (by linarith [(step n h i hi).1,GramLift.unit i,abs_nonneg (remn n h i)])
    ((step n h i hi).2 hp)

theorem exactEnergy (hh : 0 < h) : energy n h = (count n h:ℝ)*(h:ℝ)^2 := by
  unfold count energy
  rw [← nsmul_eq_mul,← sum_const]
  rw [← sum_subset (filter_subset (fun i => pulse n h i ≠ 0) (band n 1))
      (show ∀ i ∈ band n 1, i ∉ (band n 1).filter (fun j => pulse n h j ≠ 0) →
        (pulse n h i)^2 = 0 by
         intro i hi ht
         simp [hi] at ht
         simp [ht])]
  apply sum_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  have hv : n < i := by simpa [band] using (mem_Ioc.mp ha).1
  rw [← sq_abs,hit n h hh hv hb]

theorem identity (hn : 1 ≤ n) (hh : 0 < h) :
    (count n h:ℝ)*(h:ℝ)^2 + (remn n h (top n))^2 = diag n - 2*work n h := by
  rw [← exactEnergy n h hh,account n h hn]

theorem parentsOutside {i : ℕ} (hi : i ∈ band n 1) (hi1 : 1 < i) (hc : i.Coprime 6) :
    i / i.minFac < n := by
  have hp := Nat.minFac_prime (show i ≠ 1 by omega)
  have ht : i ≤ top n := by simpa [band] using (mem_Ioc.mp hi).2
  have e := hc.of_dvd_left (Nat.minFac_dvd i)
  have p : 3 ≤ i.minFac := by
    by_contra! t
    have a := hp.two_le
    rw [show i.minFac = 2 by omega] at e
    contradiction
  rw [Nat.div_lt_iff_lt_mul hp.pos]
  nlinarith [top_le n]
end
#print axioms integralStep
#print axioms integralHeight
#print axioms hit
#print axioms exactEnergy
#print axioms identity
#print axioms parentsOutside
end PrimeWalk
