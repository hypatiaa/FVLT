module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Chebyshev expansion of the powers on the real logarithm interval. -/

@[expose] public section

open scoped BigOperators
open Complex Polynomial

namespace FVLT.PhaseAwarePanels.NextPanel.PanelBatch

open Polynomial.Chebyshev

noncomputable def nextCheb (k : ℤ) (x : ℝ) : ℂ := (((T ℝ k).eval x : ℝ) : ℂ)

private theorem nextCheb_abs (k : ℤ) {x : ℝ} (hx : |x| ≤ 1) : ‖nextCheb k x‖ ≤ 1 := by
  rw [nextCheb, Complex.norm_real, Real.norm_eq_abs]
  exact abs_eval_T_real_le_one k hx

private theorem cheb_neg (k : ℤ) (x : ℝ) : nextCheb (-k) x = nextCheb k x := by
  simp [nextCheb]

theorem cheb_abs_index (k : ℤ) (x : ℝ) : nextCheb k x = nextCheb (k.natAbs : ℤ) x := by
  by_cases hk : 0 ≤ k
  · rw [Int.natAbs_of_nonneg hk]
  · rw [Int.ofNat_natAbs_of_nonpos (by omega), cheb_neg]

/-- The real part of the binomial expansion of `(exp(iθ)+exp(-iθ))^n`. -/
theorem cheb_expand_pow (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (x : ℂ)^n = (1/2 : ℂ)^n *
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℂ) * nextCheb ((2*(k : ℤ)) - n) x := by
  let θ := Real.arccos x
  have hxc : Real.cos θ = x := Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2
  let t : ℂ := (θ : ℂ)*I
  have hcos : Complex.exp t + Complex.exp (-t) = 2*(x : ℂ) := by
    have ht : t = (θ : ℂ)*I := rfl
    rw [ht, Complex.exp_mul_I, show -((θ : ℂ)*I) = ((-θ : ℝ) : ℂ)*I by push_cast; ring,
      Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, hxc]
    ring
  have hexp (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      (Complex.exp t)^k * (Complex.exp (-t))^(n-k) =
      Complex.exp ((((2*(k : ℝ) - n)*θ : ℝ) : ℂ)*I) := by
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [t, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, Nat.cast_sub hkn]
    ring
  have h := congrArg Complex.re (add_pow (Complex.exp t) (Complex.exp (-t)) n)
  rw [hcos] at h
  simp only [Complex.re_sum] at h
  have hs : (∑ j ∈ Finset.range (n+1),
      ((Complex.exp t)^j * (Complex.exp (-t))^(n-j) * (n.choose j : ℂ)).re) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ) * (T ℝ ((2*(k : ℤ))-n)).eval x := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [hexp k hk, Complex.mul_re, Complex.exp_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im, zero_mul, mul_zero,
      sub_zero, mul_one, add_zero, Real.exp_zero, one_mul, ← hxc, T_real_cos]
    push_cast
    ring
  rw [hs] at h
  have hleft : ((2*(x : ℂ))^n).re = (2*x)^n := by
    rw [show 2*(x : ℂ) = ((2*x : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hleft] at h
  have hh := congrArg Complex.ofReal h
  simp only [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Complex.ofReal_natCast, nextCheb] at hh ⊢
  rw [← hh]
  rw [← mul_pow]
  congr 1
  ring

theorem cheb_norm (k : ℤ) {x : ℝ} (hx : |x| ≤ 1) : ‖nextCheb k x‖ ≤ 1 :=
  nextCheb_abs k hx

end FVLT.PhaseAwarePanels.NextPanel.PanelBatch
