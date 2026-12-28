import Mathlib
open Finset
namespace Family
def c (p n : ℕ) : ℤ := (if p ∣ n then (p : ℤ) else 0) - 1
-- Squarefree Ramanujan factors, one for each of 5,35,55,385.
def hidden (n : ℕ) : ℤ :=
  c 5 n + c 5 n*c 7 n + c 5 n*c 11 n + c 5 n*c 7 n*c 11 n
theorem fiveSite (n : ℕ) : hidden n =
    77 * (if 77 ∣ n then (if 385 ∣ n then 4 else -1) else 0) := by
  unfold hidden c
  split_ifs <;> omega
theorem familySum (I : Finset ℕ) (w : ℕ → ℤ) :
    ∑ n ∈ I, hidden n * w n =
    77 * (5 * ∑ n ∈ I.filter (fun n => 385 ∣ n), w n -
    ∑ n ∈ I.filter (fun n => 77 ∣ n), w n) := by
  simp only [sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [fiveSite]
  split_ifs <;> omega
theorem no_reuse (I : Finset ℕ) (f g : ℕ → ℤ)
    (h : ∀ n ∈ I, 77 ∣ n → f n = g n) :
    ∑ n ∈ I, hidden n * f n = ∑ n ∈ I, hidden n * g n := by
  apply sum_congr rfl
  intro n hn
  by_cases a : 77 ∣ n
  · rw [h n hn a]
  · simp [fiveSite,a]
end Family
#print axioms Family.familySum
#print axioms Family.no_reuse
