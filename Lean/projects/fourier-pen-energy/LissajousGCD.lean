import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LissajousGCD

/-! ## 1. Exact GCD Dichotomy: `d = gcd(A, B)` vs `h = gcd(A - B, A + B)` -/

theorem gcd_sum_diff_bounds {A B : ℕ} (hBA : B ≤ A) :
    Nat.gcd A B ∣ Nat.gcd (A - B) (A + B) ∧
    Nat.gcd (A - B) (A + B) ∣ 2 * Nat.gcd A B := by
  constructor
  · apply Nat.dvd_gcd
    · exact Nat.dvd_sub (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
    · exact Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  · have h1 : Nat.gcd (A - B) (A + B) ∣ 2 * A := by
      have heq : 2 * A = (A - B) + (A + B) := by omega
      rw [heq]
      exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (A - B) (A + B) ∣ 2 * B := by
      have heq : 2 * B = (A + B) - (A - B) := by omega
      rw [heq]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h1 h2

theorem gcd_sum_diff_dichotomy {A B : ℕ} (hBA : B ≤ A) :
    Nat.gcd (A - B) (A + B) = Nat.gcd A B ∨
    Nat.gcd (A - B) (A + B) = 2 * Nat.gcd A B := by
  obtain ⟨hdh, hh2d⟩ := gcd_sum_diff_bounds hBA
  obtain ⟨k, hk⟩ := hdh
  rw [hk] at hh2d ⊢
  by_cases hd0 : Nat.gcd A B = 0
  · left; simp [hd0]
  · have hk2 : k ∣ 2 := by
      obtain ⟨m, hm⟩ := hh2d
      refine ⟨m, ?_⟩
      have hmul : Nat.gcd A B * (k * m) = Nat.gcd A B * 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) hmul.symm
    have hkle : k ≤ 2 := Nat.le_of_dvd (by decide) hk2
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hk2 (by decide)
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · left; ring
    · right; ring

theorem shell26_presets_exact :
    (Nat.gcd 130 6 = 2 ∧ Nat.gcd (130 - 6) (130 + 6) = 4 ∧ (130 - 6) / 4 = 31 ∧ (130 + 6) / 4 = 34) ∧
    (Nat.gcd 130 7 = 1 ∧ Nat.gcd (130 - 7) (130 + 7) = 1 ∧ (130 - 7) / 1 = 123 ∧ (130 + 7) / 1 = 137) ∧
    (Nat.gcd 104 3 = 1 ∧ Nat.gcd (104 - 3) (104 + 3) = 1 ∧ (104 - 3) / 1 = 101 ∧ (104 + 3) / 1 = 107) := by
  decide

/-! ## 2. Obstruction to Integer-Time 3-Pen Zeros When `3 ∤ Q` -/

theorem no_integer_three_pen_zero_of_not_three_dvd_Q {Q B s k : ℤ}
    (h3Q : ¬ (3 ∣ Q)) :
    3 * B * s ≠ Q * (6 * k + 2) ∧ 3 * B * s ≠ Q * (6 * k - 2) := by
  have hqmod : Q % 3 = 1 ∨ Q % 3 = 2 := by omega
  constructor <;> intro h
  · have hl : (3 * B * s) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 (B * s)
    have hr : (Q * (6 * k + 2)) % 3 = ((Q % 3) * ((6 * k + 2) % 3)) % 3 := Int.mul_emod Q (6 * k + 2) 3
    have h2 : (6 * k + 2) % 3 = 2 := by omega
    rw [h, hr, h2] at hl
    rcases hqmod with hq | hq <;> rw [hq] at hl <;> norm_num at hl
  · have hl : (3 * B * s) % 3 = 0 := by rw [mul_assoc]; exact Int.mul_emod_right 3 (B * s)
    have hr : (Q * (6 * k - 2)) % 3 = ((Q % 3) * ((6 * k - 2) % 3)) % 3 := Int.mul_emod Q (6 * k - 2) 3
    have h1 : (6 * k - 2) % 3 = 1 := by omega
    rw [h, hr, h1] at hl
    rcases hqmod with hq | hq <;> rw [hq] at hl <;> norm_num at hl

/-! ## 3. Signed Arithmetic Weight Obstruction at Continuous 3-Pen Zero `ω = e^{2πi/3}` -/

theorem three_pen_zero_iff_equal_weights {ω : ℂ} (hsum : 1 + ω + ω ^ 2 = 0)
    (him : ω.im ≠ 0) (w₀ w₁ w₂ : ℝ) :
    (w₀ : ℂ) + (w₁ : ℂ) * ω + (w₂ : ℂ) * ω ^ 2 = 0 ↔ w₀ = w₁ ∧ w₁ = w₂ := by
  have hω2 : ω ^ 2 = -1 - ω := by
    apply eq_of_sub_eq_zero
    calc ω ^ 2 - (-1 - ω) = 1 + ω + ω ^ 2 := by ring
      _ = 0 := hsum
  constructor
  · intro h
    rw [hω2] at h
    have hre := congrArg Complex.re h
    have him0 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.neg_re,
      Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.add_im, Complex.mul_im, Complex.sub_im, Complex.neg_im,
      Complex.one_im, Complex.zero_im, sub_zero, zero_mul, add_zero, zero_add] at hre him0
    have h12 : w₁ - w₂ = 0 := by
      have hfac : (w₁ - w₂) * ω.im = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_right him
    have hw12 : w₁ = w₂ := sub_eq_zero.mp h12
    subst hw12
    have hw01 : w₀ = w₁ := by linarith
    exact ⟨hw01, rfl⟩
  · rintro ⟨rfl, rfl⟩
    calc (w₀ : ℂ) + (w₀ : ℂ) * ω + (w₀ : ℂ) * ω ^ 2
        = (w₀ : ℂ) * (1 + ω + ω ^ 2) := by ring
      _ = 0 := by rw [hsum, mul_zero]

end LissajousGCD
