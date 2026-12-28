import Mathlib
open Finset
namespace ShellSeed

-- Twice the cosine on the 12-clock, with r = sqrt 3.
def kernel (r : ℝ) (i : ℕ) : ℝ :=
  match i % 12 with
  | 0 => 2
  | 1 | 11 => r
  | 2 | 10 => 1
  | 4 | 8 => -1
  | 5 | 7 => -r
  | 6 => -2
  | _ => 0

def ramp (k b : ℕ) : ℝ := -(((k*b)%12 : ℕ) : ℝ)
def row (r : ℝ) (f a k : ℕ) : ℝ :=
  ∑ b ∈ range 12, ramp (k%12) b * kernel r (f*(a+12-b))

-- For anchor 1, grouped by k mod 12.
def response (r : ℝ) (k : ℕ) : ℝ :=
  match k%12 with
  | 1 => 12 + 12*r
  | 5 => 12
  | 7 => -12 + 12*r
  | 11 => -12
  | _ => 0

theorem at_one (r : ℝ) (k : ℕ) : row r 1 1 k = response r k := by
  have hh : k%12 < 12 := Nat.mod_lt _ (by decide)
  unfold row response
  generalize k%12 = j at *
  interval_cases j <;> norm_num [sum_range_succ,ramp,kernel] <;> ring
end ShellSeed
