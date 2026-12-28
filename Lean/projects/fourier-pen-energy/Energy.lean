import Tick
open FourierHelix Finset
namespace Tick

lemma power (x : ℝ) (j : ℕ) : phase (j*x) = phase x ^ j := by
  induction j with
  | zero => simp [phase]
  | succ j ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add, ih, pow_succ]

lemma vanish {x : ℝ} {n : ℕ} (hn : phase (n*x) = 1) (hx : phase x ≠ 1) :
    ∑ j ∈ range n, phase (j*x) = 0 := by
  simp_rw [power]
  rw [power] at hn
  apply (mul_eq_zero.mp (show (∑ j ∈ range n, phase x ^ j) * (phase x - 1) = 0 by
    rw [geom_sum_mul, hn, sub_self])).resolve_right (sub_ne_zero.mpr hx)

lemma pair_vanish {x : ℝ} {n : ℕ} (hn : phase (n*x) = 1) (hx : phase x ≠ 1) :
    ∑ j ∈ range n, (phase (-(j*x)) + phase (j*x)) = 0 := by
  have hm : phase (n * (-x)) = 1 := by rw [mul_neg, phase_neg, hn, inv_one]
  have h : phase (-x) ≠ 1 := by rw [phase_neg]; simpa using hx
  rw [sum_add_distrib, vanish hn hx, add_zero]
  simpa only [mul_neg] using vanish hm h

theorem mean_energy {x : ℝ} {n : ℕ} (hn : phase (n*x) = 1)
    (hx : phase x ≠ 1) (h2 : phase (2*x) ≠ 1) :
    ∑ j ∈ range n, (1 + 2 * Real.cos (Real.pi*(j*x)))^2 = 3 * (n:ℝ) := by
  have hn2 : phase (n*(2*x)) = 1 := by
    rw [show (n:ℝ)*(2*x) = n*x+n*x by ring, phase_add, hn, one_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have expand (j : ℕ) :
      (((1 + 2 * Real.cos (Real.pi*(j*x)))^2 : ℝ) : ℂ) =
      3 + 2 * (phase (-(j*x)) + phase (j*x)) +
      (phase (-(j*(2*x))) + phase (j*(2*x))) := by
    rw [phase_pair, phase_pair, show Real.pi*(j*(2*x)) = 2*(Real.pi*(j*x)) by ring, Real.cos_two_mul]
    push_cast
    ring
  simp_rw [expand]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, pair_vanish hn hx, pair_vanish hn2 h2]
  simp [mul_comm]
end Tick
#print axioms Tick.mean_energy
