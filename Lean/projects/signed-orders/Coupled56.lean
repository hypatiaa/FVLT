import Restrict55
open Finset ArithmeticFunction Restrict55 D55Dynamics
namespace Coupled56
noncomputable section

theorem diff (x k : ℕ) :
    M ((x+1)/k) - M (x/k) = if k ∣ x+1 then moebius ((x+1)/k) else 0 := by
  by_cases h : k ∣ x+1
  · rw [ite_eq_left h, Nat.succ_div_of_dvd h]
    unfold M
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    omega
  · rw [ite_eq_right h, Nat.succ_div_of_not_dvd h, sub_self]

theorem total (x : ℕ) :
    ∑ k ∈ range (x+1), M (x/k) = if x = 0 then 0 else 1 := by
  induction x with
  | zero => simp [M]
  | succ x ih =>
    have e : (∑ k ∈ range (x+2), M (x/k)) = if x = 0 then 0 else 1 := by
      rw [sum_range_succ, ih, Nat.div_eq_of_lt (Nat.lt_succ_self x)]
      simp [M]
    have h : (∑ k ∈ range (x+2), M ((x+1)/k)) - (∑ k ∈ range (x+2), M (x/k)) =
        if x+1 = 1 then 1 else 0 := by
      rw [← sum_sub_distrib]
      simp_rw [diff]
      rw [← sum_filter, Nat.filter_dvd_eq_divisors (Nat.succ_ne_zero x)]
      rw [Nat.sum_div_divisors, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    rw [e] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hx : x = 0
    · rw [ite_eq_left hx, ite_eq_left (show x+1 = 1 by omega), sub_zero] at h
      exact h
    · rw [ite_eq_right hx, ite_eq_right (show x+1 ≠ 1 by omega), sub_eq_zero] at h
      exact h

theorem dilation (x : ℕ) (hx : 0 < x) :
    ∑ k ∈ range (x+1), (V (x/k) - V (x/k/3)) = 1 := by
  simp_rw [← bridge]
  exact (total x).trans (ite_eq_right hx.ne')

#print axioms dilation
end
end Coupled56
