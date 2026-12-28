import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IntegerCrossings

/-! ## 1. Exact Integer Opposite-Hopf Crossing Obstructions & Witnesses -/

/-- Whenever `Q` is odd (`Q % 2 = 1`), NO integer time `s` can satisfy the opposite-Hopf
condition `2 * t₂ * s = (2 * k + 1) * Q`. Rules out `Q = 5` and all odd `Q` unconditionally. -/
theorem no_integer_opposite_hopf_of_odd_Q {Q t₂ s k : ℤ} (hQ : Q % 2 = 1) :
    2 * t₂ * s ≠ (2 * k + 1) * Q := by
  intro h
  have hl : (2 * t₂ * s) % 2 = 0 := by
    rw [mul_assoc]
    exact Int.mul_emod_right 2 (t₂ * s)
  have hr : ((2 * k + 1) * Q) % 2 = (((2 * k + 1) % 2) * (Q % 2)) % 2 :=
    Int.mul_emod (2 * k + 1) Q 2
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  rw [h, hr, h1, hQ] at hl
  norm_num at hl

/-- Whenever `t₂ = 0` and `Q ≠ 0`, NO integer time `s` satisfies `2 * 0 * s = (2 * k + 1) * Q`.
Rules out `Q = 6, t₁ = 1, t₂ = 0`. -/
theorem no_integer_opposite_hopf_of_t2_zero {Q s k : ℤ} (hQ : Q ≠ 0) :
    2 * (0 : ℤ) * s ≠ (2 * k + 1) * Q := by
  intro h
  have h0 : (2 * k + 1) * Q = 0 := by linarith
  rcases mul_eq_zero.mp h0 with hk | hq
  · omega
  · exact hQ hq

/-- Exact verified integer opposite-Hopf witnesses for `Q = 26, t₂ = 11, s = 13`
and positive control `Q = 6, t₂ = 1, s = 3`. -/
theorem exact_witnesses_Q26_and_Q6 :
    (2 * (11 : ℤ) * 13 = (2 * 5 + 1) * 26) ∧
    (2 * (1 : ℤ) * 3 = (2 * 0 + 1) * 6) := by
  decide

/-- Positive control `Q = 6, t₂ = 1` crossing times (`2 * 1 * s = (2 * k + 1) * 6`)
are all divisible by `3`, hence have ZERO intersection with the coprime-6 Möbius support. -/
theorem Q6_crossing_times_divisible_by_3 {s k : ℤ} (h : 2 * (1 : ℤ) * s = (2 * k + 1) * 6) :
    (3 : ℤ) ∣ s := by
  refine ⟨2 * k + 1, ?_⟩
  linarith

/-! ## 2. Per-Tick Flank Cancellation vs. Weight, Center, and Non-Equatorial Obstructions -/

/-- At opposite Hopf phases (`u` and `-u`, `u ≠ 0`), real-weighted flanks cancel
if and only if their weights are equal (`w₁ = w₂`). Opposite arithmetic signs (`w₁ = -w₂ ≠ 0`)
turn opposite Hopf phases CONSTRUCTIVE (`2 * w₁ * u ≠ 0`). -/
theorem flank_cancel_iff_equal_weights {w₁ w₂ : ℝ} {u : ℂ} (hu : u ≠ 0) :
    (w₁ : ℂ) * u + (w₂ : ℂ) * (-u) = 0 ↔ w₁ = w₂ := by
  have hfac : (w₁ : ℂ) * u + (w₂ : ℂ) * (-u) = ((w₁ - w₂ : ℝ) : ℂ) * u := by
    push_cast; ring
  rw [hfac, mul_eq_zero]
  constructor
  · intro h
    rcases h with hdiff | hu0
    · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
    · exact absurd hu0 hu
  · rintro rfl
    left; simp

/-- When flanks cancel (`f₁ + f₂ = 0`), adding a nonzero center pen (`w₀ ≠ 0`, `z₀ ≠ 0`)
prevents odd-comb cancellation. -/
theorem odd_comb_center_survives_flank_cancel {w₀ : ℝ} (hw₀ : w₀ ≠ 0) {z₀ f₁ f₂ : ℂ}
    (hz₀ : z₀ ≠ 0) (hflank : f₁ + f₂ = 0) :
    (w₀ : ℂ) * z₀ + (f₁ + f₂) ≠ 0 := by
  rw [hflank, add_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hw₀) hz₀

/-- Off the Clifford equator (`ρ > 0`, `ρ ≠ 1`), the sum of the two Hopf `z`-coordinates
`2 * (ρ^2 - 1) / (ρ^2 + 1)` is strictly nonzero, so the two Hopf points are NOT antipodal on `S²`. -/
theorem hopf_z_sum_nonzero_of_non_equatorial {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_ne : ρ ≠ 1) :
    2 * (ρ ^ 2 - 1) / (ρ ^ 2 + 1) ≠ 0 := by
  have hden : ρ ^ 2 + 1 ≠ 0 := by nlinarith
  have hnum : ρ ^ 2 - 1 ≠ 0 := by
    intro h
    have hsq : (ρ - 1) * (ρ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq with h1 | h2
    · exact hρ_ne (sub_eq_zero.mp h1)
    · linarith
  exact div_ne_zero (mul_ne_zero (by norm_num) hnum) hden

end IntegerCrossings
