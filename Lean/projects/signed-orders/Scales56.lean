import Coupled56
open Finset D55Dynamics
namespace Scales56
noncomputable section
lemma vz : V 0 = 0 := by simp [V, band]

theorem scales (x : ℕ) (hx : 0 < x) :
    ∑ k ∈ range (x+1) with ¬3 ∣ k, V (x/k) = 1 := by
  have e : (∑ k ∈ range (x+1), V (x/k/3)) =
      ∑ k ∈ range (x+1) with 3 ∣ k, V (x/k) := by
    calc
      _ = ∑ k ∈ range (x/3+1), V (x/k/3) := by
        symm
        apply sum_subset (range_mono (by omega))
        intro k hk h
        simp only [mem_range] at hk h
        rw [Nat.div_div_eq_div_mul, Nat.div_eq_of_lt (by omega), vz]
      _ = _ := by
        apply sum_bij (fun k _ => k*3)
        · intro k hk
          simp only [mem_range] at hk
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_left _ _⟩
        · intros; omega
        · intro b hb
          obtain ⟨hb, hd⟩ := mem_filter.mp hb
          rw [mem_range] at hb
          exact ⟨b/3, mem_range.mpr (by omega), Nat.div_mul_cancel hd⟩
        · intros; rw [Nat.div_div_eq_div_mul]
  have h := Coupled56.dilation x hx
  rw [sum_sub_distrib, e, ← sum_filter_add_sum_filter_not _ (fun k => 3 ∣ k)] at h
  omega

def A (x : ℕ) : ℤ := x - (x/3 : ℕ)
theorem count3 (x : ℕ) :
    (∑ k ∈ range (x+1) with ¬3 ∣ k, (1:ℤ)) = A x := by
  induction x with
  | zero => simp [A]
  | succ x ih =>
    rw [sum_filter, sum_range_succ, ← sum_filter, ih]
    unfold A
    split <;> omega

theorem balance (x : ℕ) (hx : 0 < x) :
    ∑ k ∈ range (x/2+1) with ¬3 ∣ k, V (x/k) = 1 - (A x - A (x/2)) := by
  have e : (∑ k ∈ range (x/2+1) with ¬3 ∣ k, (V (x/k) - 1)) =
      ∑ k ∈ range (x+1) with ¬3 ∣ k, (V (x/k) - 1) := by
    apply sum_subset (filter_subset_filter _ (range_mono (by omega)))
    intro k hk hn
    simp only [mem_filter,mem_range] at hk hn
    have he : x/k = 1 := by
      have hk0 : 0 < k := by omega
      have hl : 1 ≤ x/k := (Nat.le_div_iff_mul_le hk0).mpr (by simpa using hk.1)
      have hu : x/k < 2 := (Nat.div_lt_iff_lt_mul hk0).mpr (by omega)
      omega
    rw [he]
    have h1 := Restrict55.step 0
    rw [sub_eq_zero]
    simpa [vz, Restrict55.cut] using h1
  rw [sum_sub_distrib, sum_sub_distrib, scales x hx, count3, count3] at e
  omega
#print axioms balance
end
end Scales56
