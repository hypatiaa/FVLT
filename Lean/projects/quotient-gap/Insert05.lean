import Mathlib
open Finset ArithmeticFunction
namespace Insert05

theorem divisor_zero (n : ℕ) (hn : 1 < n) :
    (∑ e ∈ n.divisors, ArithmeticFunction.moebius e) = 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
  simp [ne_of_gt hn]

theorem complete_row (s : Finset ℕ) (hs : ∀ n ∈ s, 1 < n) :
    (∑ n ∈ s, ∑ e ∈ n.divisors, ArithmeticFunction.moebius e) = 0 := by
  exact sum_eq_zero fun n hn => divisor_zero n (hs n hn)

theorem signed_insert (s : Finset ℕ) (k : ℕ) (hk : k ∉ s)
    (F : ℕ → ℕ → ℤ) (sym : ∀ i j, F i j = F j i)
    (hz : ∑ j ∈ insert k s, F k j = 0) :
    (∑ i ∈ insert k s, ∑ j ∈ insert k s, F i j) =
    (∑ i ∈ s, ∑ j ∈ s, F i j) - F k k := by
  rw [sum_insert hk, hz, zero_add]
  simp only [sum_insert hk, sum_add_distrib]
  have eq : (∑ i ∈ s, F i k) = ∑ i ∈ s, F k i := sum_congr rfl fun i _ => sym i k
  rw [eq]
  rw [sum_insert hk] at hz
  omega

theorem fixed_jump (s : Finset ℕ) (k : ℕ) (hk : k ∉ s)
    (F : ℕ → ℕ → ℤ) (sym : ∀ i j, F i j = F j i)
    (hz : ∑ j ∈ insert k s, F k j = 0)
    (old : ℤ) (same : (∑ i ∈ insert k s, ∑ j ∈ insert k s, F i j) = old) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) - old = F k k := by
  rw [signed_insert s k hk F sym hz] at same
  omega

theorem omitted_square (s t : Finset ℕ) (hd : Disjoint s t)
    (F : ℕ → ℕ → ℤ) (sym : ∀ i j, F i j = F j i)
    (hz : ∀ i ∈ t, ∑ j ∈ s ∪ t, F i j = 0) :
    (∑ i ∈ s, ∑ j ∈ s, F i j) =
    (∑ i ∈ s ∪ t, ∑ j ∈ s ∪ t, F i j) + ∑ i ∈ t, ∑ j ∈ t, F i j := by
  have zero : (∑ i ∈ t, ∑ j ∈ s ∪ t, F i j) = 0 := sum_eq_zero hz
  rw [sum_union hd, zero, add_zero]
  simp only [sum_union hd, sum_add_distrib] at zero ⊢
  have flip : (∑ i ∈ s, ∑ j ∈ t, F i j) = ∑ j ∈ t, ∑ i ∈ s, F j i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => sym i j
  rw [flip]
  omega

theorem tail_budget (X D a : ℕ) (hx : X < (D+a+1)^2)
    (ha : a ≤ D+1) (hs : a^2 ≤ D+a) :
    (X/(D+1) - D)^2 ≤ 9*(D+a) := by
  have h : X/(D+1) < D+1+3*a := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < D+1)).mpr
    nlinarith [Nat.mul_le_mul_left a ha]
  have hw : X/(D+1) - D ≤ 3*a := by omega
  nlinarith [Nat.mul_self_le_mul_self hw]

#print axioms tail_budget
#print axioms omitted_square
#print axioms divisor_zero
#print axioms complete_row
#print axioms signed_insert
#print axioms fixed_jump
end Insert05
