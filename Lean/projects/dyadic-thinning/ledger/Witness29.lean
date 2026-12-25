import Pair29
namespace Balance29
def data1031 (a : ℕ) : ℤ :=
  match a with
  | 5 => -2 | 7 => 2 | 11 => -1 | 13 => 1 | 17 => -5 | 19 => -3
  | 23 => 5 | 29 => -1 | 31 => -5 | 35 => -2 | _ => 0
def data1990 (a : ℕ) : ℤ :=
  match a with
  | 1 => 2 | 5 => -7 | 7 => -4 | 11 => -3 | 13 => -6 | 17 => 8
  | 19 => 4 | 25 => -3 | 29 => 3 | 31 => -1 | 35 => -2 | _ => 0
set_option maxHeartbeats 2000000 in
theorem positiveCross : mass data1031 = -11 ∧ energy data1031 = 99 ∧
    (∑ u ∈ U.erase 1, corr data1031 u) = 22 := by
  rw [cross]
  decide +kernel
set_option maxHeartbeats 2000000 in
theorem threePositive : corr data1990 17 = 106 ∧ corr data1990 19 = 2 ∧
    corr data1990 35 = 64 ∧ corr data1990 5 = -76 := by decide +kernel
theorem adaptive (X : ℕ) (u : ℕ) (hu : u ∈ U) (h : corr (v X) u ≤ 0) :
    (∑ n ∈ Finset.Ioc (X/2) X, Disp23.c n)^2 ≤ 6 * energy (v X) := by
  rw [← classes]
  linarith [pairBound (v X) u hu]
#print axioms positiveCross
#print axioms threePositive
#print axioms adaptive
end Balance29
