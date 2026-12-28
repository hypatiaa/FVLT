import Mathlib

namespace Strip27

theorem strip (N e h m : ℕ) (he : 0 < e) (hh : 0 < h) :
    (m*e ≤ N ∧ N < m*h) ↔ (N/h < m ∧ m ≤ N/e) := by
  rw [Nat.div_lt_iff_lt_mul hh, Nat.le_div_iff_mul_le he]
  exact and_comm

theorem last (N d n e h : ℕ) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (clock : N / (d*e) = n) :
    N / (d*h) < n ↔ (N/h < d*n ∧ d*n ≤ N/e) := by
  rw [← strip N e h (d*n) he hh, Nat.div_lt_iff_lt_mul (Nat.mul_pos hd hh)]
  have t := (Nat.le_div_iff_mul_le (Nat.mul_pos hd he)).mp clock.ge
  rw [← mul_assoc, mul_comm n d] at t ⊢
  exact (and_iff_right t).symm

theorem narrow (N e h m k : ℕ) (he : 0 < e) (hh : 0 < h)
    (width : N/e ≤ N/h + 1)
    (a : m*e ≤ N ∧ N < m*h) (b : k*e ≤ N ∧ N < k*h) : m = k := by
  rw [strip N e h _ he hh] at a b
  omega

theorem fringe (p q r L U : ℤ) (split : p = r + q)
    (lo : |p| ≤ L) (hi : U ≤ |q|) : U - L ≤ |r| := by
  simp only [abs_eq_max_neg] at *
  omega

theorem gain (P M : ℤ) :
    P + M - |P-M| = 2 * min P M := by
  simp only [abs_eq_max_neg]
  omega

theorem collective (I : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i ∈ I, |f i|) - |∑ i ∈ I, f i| =
      2 * min (∑ i ∈ I, max (f i) 0) (∑ i ∈ I, max (-f i) 0) := by
  rw [← gain, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have a : (∑ i ∈ I, (max (f i) 0 + max (-f i) 0)) = ∑ i ∈ I, |f i| := by
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_eq_max_neg]
    omega
  have b : (∑ i ∈ I, (max (f i) 0 - max (-f i) 0)) = ∑ i ∈ I, f i := by
    apply Finset.sum_congr rfl
    intro i _
    omega
  rw [a, b]

theorem two_levels (w p m r s : ℤ) :
    w - |(p-m)+(r-s)| =
      (w - (p+m+r+s)) + (p+m-|p-m|) + (r+s-|r-s|) +
      (|p-m|+|r-s|-|(p-m)+(r-s)|) := by
  ring

end Strip27
#print axioms Strip27.strip
#print axioms Strip27.last
#print axioms Strip27.narrow
#print axioms Strip27.fringe
#print axioms Strip27.gain
#print axioms Strip27.two_levels
#print axioms Strip27.collective
