import Fixed54
open Finset ArithmeticFunction Fixed54
namespace Blocks54
def slice (k : ℕ) : ℚ := ∑ a ∈ Ioc (k/2) k, (mass a : ℚ)
def delta (k : ℕ) : ℚ := 1/(k:ℚ) - 1/((k:ℚ)+1)

lemma telesc (a b : ℕ) (h : a ≤ b) :
    ∑ k ∈ Ico a b, delta k = 1/(a:ℚ) - 1/(b:ℚ) := by
  have ht := sum_Ico_sub (fun n : ℕ => 1/(n:ℚ)) h
  simpa [delta] using congrArg Neg.neg ht

lemma single (K a : ℕ) (ha : a ∈ grid K) :
    (∑ k ∈ grid K, if a ∈ Ioc (k/2) k then delta k else 0) =
      (width K a : ℚ) / (2 * ((K:ℚ)+1) * a) := by
  obtain ⟨lo,up⟩ := mem_Icc.mp ha
  rw [← sum_filter]
  have hs : (grid K).filter (fun k => a ∈ Ioc (k/2) k) = Ico a (min (2*a) (K+1)) := by
    ext k
    simp only [mem_filter,grid,mem_Icc,mem_Ioc,mem_Ico]
    omega
  rw [hs,telesc _ _ (by omega)]
  have hn : (a:ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  unfold width
  by_cases h : 2*a ≤ K+1
  · rw [min_eq_left h,min_eq_left (by omega)]
    push_cast
    field_simp
    ring
  · rw [min_eq_right (by omega),min_eq_right (by omega)]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : a ≤ K+1)]
    push_cast
    field_simp


theorem exact_coeff (K : ℕ) : (∑ k ∈ grid K, slice k * delta k) = coeff K := by
  have inner (k : ℕ) (hk : k ∈ grid K) :
      slice k * delta k = ∑ a ∈ grid K, (mass a : ℚ) *
        (if a ∈ Ioc (k/2) k then delta k else 0) := by
    have h := mem_Icc.mp hk
    have he : (grid K).filter (fun a => a ∈ Ioc (k/2) k) = Ioc (k/2) k := by
      ext a
      simp only [mem_filter,grid,mem_Icc,mem_Ioc]
      omega
    simp only [mul_ite,mul_zero,← sum_filter,he,slice,sum_mul]
  rw [sum_congr rfl inner, sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← mul_sum, single K a ha,mul_div_assoc]

theorem no_fixed_balance (K : ℕ) (hk : 5 ≤ K) :
    (∑ k ∈ grid K, slice k * delta k) ≠ 0 := by
  rw [exact_coeff]
  exact coeff_nonzero K hk
#print axioms no_fixed_balance
end Blocks54
