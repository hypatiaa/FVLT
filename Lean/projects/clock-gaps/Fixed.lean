import Mathlib
open Finset
namespace Fixed
def localScore (p a : ℕ) : ℤ :=
  if p ∣ a then 0 else if p*p ∣ a+6 then 0 else if p ∣ a+6 then -1 else 1

theorem local5 : (∑ a ∈ range 25, localScore 5 a) = 11 := by decide +kernel
theorem local7 : (∑ a ∈ range 49, localScore 7 a) = 29 := by decide +kernel

def align (a : ℕ) : ℤ := if a % 2 = 1 ∧ a+6 < 64 then 1 else 0
theorem aligned : (∑ a ∈ range 64, align a) = 29 := by decide +kernel

theorem joint :
    (∑ i ∈ range 64, ∑ a ∈ range 25, ∑ b ∈ range 49,
      align i * localScore 5 a * localScore 7 b) = 9251 := by
  simp_rw [← mul_sum, local7, ← sum_mul, ← mul_sum, local5, ← sum_mul, aligned]
  norm_num

theorem centered (s : Finset ℕ) (f : ℕ → ℚ) (m : ℚ) :
    ∑ i ∈ s, f i = (∑ i ∈ s, (f i - m)) + s.card * m := by
  simp [sum_sub_distrib]
#print axioms joint
end Fixed
