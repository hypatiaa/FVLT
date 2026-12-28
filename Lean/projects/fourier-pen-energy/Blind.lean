import Wheel
open Finset
namespace Blind
-- Every retained linear measurement factors through the 77 fibre sums.
def readout (a x : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range 385, a (j % 77) * x j
def exchange (x : ℕ → ℤ) (c : ℤ) (j : ℕ) :=
  x j + (if j = 1 then c else 0) - (if j = 155 then c else 0)
theorem invisible (a x : ℕ → ℤ) (c : ℤ) :
    readout a (exchange x c) = readout a x := by
  simp only [readout, exchange, mul_sub, mul_add, mul_ite, mul_zero,
    sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_range]
  norm_num
theorem visible (x : ℕ → ℤ) (c : ℤ) :
    Wheel.target (exchange x c) = Wheel.target x + 5*c := by
  norm_num [Wheel.target, exchange]
  ring
theorem supportSwap (x : ℕ → ℤ) (h : x 155 = -x 1) (j : ℕ) :
    |exchange x (-2*x 1) j| = |x j| := by
  unfold exchange
  by_cases a : j = 1
  · subst j
    norm_num
    rw [show x 1 + -(2 * x 1) = -x 1 by ring, abs_neg]
  by_cases b : j = 155
  · subst j
    norm_num [h]
    ring_nf
  simp [a,b]
end Blind
#print axioms Blind.invisible
#print axioms Blind.visible
#print axioms Blind.supportSwap
