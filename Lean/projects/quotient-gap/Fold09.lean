import Mathlib

namespace Fold09

theorem axis_cap (a b M m n : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hm : a ≤ M * m) (hn : b ≤ M * n) :
    |a - b| ≤ M * max m n := by
  have h := mul_le_mul_of_nonneg_left (le_max_left m n) hM
  have k := mul_le_mul_of_nonneg_left (le_max_right m n) hM
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem row_cap {ι : Type} (S : Finset ι) (a b m n : ι → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hm : ∀ i ∈ S, a i ≤ M * m i) (hn : ∀ i ∈ S, b i ≤ M * n i) :
    ∑ i ∈ S, (a i - b i)^2 ≤ M^2 * ∑ i ∈ S, (max (m i) (n i))^2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := axis_cap _ _ _ _ _ (ha i hi) (hb i hi) hM (hm i hi) (hn i hi)
  rw [← mul_pow, ← sq_abs (a i - b i)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem signed_interference {ι : Type} (S : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ S, (a i - b i)^2 =
      (∑ i ∈ S, (a i)^2) + (∑ i ∈ S, (b i)^2) - 2 * ∑ i ∈ S, a i * b i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem vernier_split {ι : Type} (S : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ S, (a i + b i)^2) + (∑ i ∈ S, (a i - b i)^2) =
    2 * ((∑ i ∈ S, (a i)^2) + (∑ i ∈ S, (b i)^2)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mirror_blind {ι : Type} [Fintype ι] (J : Equiv.Perm ι) (f k : ι → ℝ)
    (hk : ∀ i, k (J i) = k i) :
    ∑ i, (f i - f (J i)) * k i = 0 := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (((Equiv.sum_comp J (fun i => f i * k i)).symm).trans
    (Finset.sum_congr rfl fun i _ => by simp [hk]))

end Fold09

#print axioms Fold09.vernier_split
#print axioms Fold09.mirror_blind

#print axioms Fold09.axis_cap
#print axioms Fold09.row_cap
#print axioms Fold09.signed_interference
