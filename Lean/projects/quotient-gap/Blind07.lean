import Mathlib
open Finset
namespace Blind07

def count6 (n : ℕ) := (n+5)/6 + (n+1)/6
def g (n : ℕ) := count6 n - count6 (n/2)

theorem zero_clocks (n : ℕ) (h : 2 ≤ n) :
    g n = 0 ↔ n ≤ 4 := by
  unfold g count6
  omega

theorem invisible (s : Finset ℕ) (p u : ℕ → ℤ) (hs : ∀ n ∈ s, 2 ≤ n)
    (hu : ∀ n ∈ s, 4 < n → u n = 0) :
    (∑ n ∈ s, (p n + u n) * (g n : ℤ)) = ∑ n ∈ s, p n * (g n : ℤ) := by
  apply sum_congr rfl
  intro n hn
  by_cases h : n ≤ 4
  · simp [(zero_clocks n (hs n hn)).mpr h]
  · simp [hu n hn (by omega)]

theorem packet_interval (e : ℕ) (he : 1 ≤ e) (h : e ≤ 9952) :
    6*33017419/(4555*e) = 4 ↔ 8699 ≤ e := by
  have h1 : 4 ≤ 6*33017419/(4555*e) ↔ 4*(4555*e) ≤ 6*33017419 :=
    Nat.le_div_iff_mul_le (by omega)
  have h2 : 6*33017419/(4555*e) < 5 ↔ 6*33017419 < 5*(4555*e) :=
    Nat.div_lt_iff_lt_mul (by omega)
  omega

theorem stock_split (s : Finset ℕ) (b v : ℕ → ℕ) :
    (∑ d ∈ s, (b d + v d)^2) =
    (∑ d ∈ s, b d ^ 2) + (∑ d ∈ s, v d ^ 2) + ∑ d ∈ s, 2*b d*v d := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

def N (p : ℕ → ℤ) (j : ℕ) : ℕ :=
  ((Icc 2 6).filter fun n => 2^j < (p n).natAbs ∧ (p n).natAbs ≤ 2^(j+1)).card

def exampleRow (n : ℕ) : ℤ := if n = 5 then 33 else if n = 6 then -33 else 0

theorem abstract_failure :
    (∑ n ∈ Icc 2 6, exampleRow n * (g n : ℤ)) = 0 ∧
    4 * N exampleRow 5 ^ 2 > N exampleRow 4 ^ 2 := by
  decide

theorem alternate_window (n : ℕ) (h : 2 ≤ n) :
    0 < count6 n - count6 (n/5) := by
  by_cases hsmall : n < 12
  · interval_cases n <;> decide
  unfold count6
  omega

#print axioms alternate_window
#print axioms abstract_failure
#print axioms zero_clocks
#print axioms invisible
#print axioms packet_interval
#print axioms stock_split
end Blind07
