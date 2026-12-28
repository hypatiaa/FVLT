import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RamanujanShells

/-! ## 1. Exact Joint vs. Separate Energy Cross Laws -/

/-- Exact real cross law: `(S₁ + S₂)^2 = (S₁^2 + S₂^2) + 2 * S₁ * S₂`,
so joint energy is strictly below separate energy iff `S₁ * S₂ < 0`,
and equals `2 * (S₁^2 + S₂^2)` (amplification) whenever `S₁ = S₂`. -/
theorem exact_cross_law_real (S₁ S₂ : ℝ) :
    (S₁ + S₂) ^ 2 = (S₁ ^ 2 + S₂ ^ 2) + 2 * S₁ * S₂ ∧
    ((S₁ + S₂) ^ 2 < S₁ ^ 2 + S₂ ^ 2 ↔ S₁ * S₂ < 0) := by
  constructor
  · ring
  · constructor <;> intro h <;> nlinarith

/-- Exact complex cross law in `Complex.normSq`:
`normSq (z₁ + z₂) = normSq z₁ + normSq z₂ + 2 * (z₁ * conj z₂).re`. -/
theorem exact_cross_law_complex (z₁ z₂ : ℂ) :
    Complex.normSq (z₁ + z₂) =
      Complex.normSq z₁ + Complex.normSq z₂ + 2 * (z₁ * starRingEnd ℂ z₂).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-! ## 2. Exact `U₁₂ = {5, 7} ∪ {1, 11}` Partition, Squares Mod 12, and Farey Row Pairs -/

/-- Exact partition of `U₁₂ = {1, 5, 7, 11}` into complementary halves `{5, 7}` and `{1, 11}`,
and exact square mod-12 law: every unit `r ∈ U₁₂` satisfies `r^2 % 12 = 1` (landing in `{1, 11}`,
never in `{5, 7}`), explaining the Chebyshev quadratic-residue bias between the two shells. -/
theorem u12_partition_and_squares :
    (({5, 7} : Finset ℕ) ∩ {1, 11} = ∅) ∧
    (({5, 7} : Finset ℕ) ∪ {1, 11} = {1, 5, 7, 11}) ∧
    (∀ r ∈ ({1, 5, 7, 11} : Finset ℕ), (r * r) % 12 = 1) := by
  decide

/-- Exact Farey complementary-pair sum on `U₁₂`:
for every anchor `a ∈ {1, 5, 7, 11}`, `(5*a)%12 + (7*a)%12 = 12` and `(1*a)%12 + (11*a)%12 = 12`. -/
theorem farey_row_complementary_sum :
    ∀ a ∈ ({1, 5, 7, 11} : Finset ℕ),
      (5 * a) % 12 + (7 * a) % 12 = 12 ∧ (1 * a) % 12 + (11 * a) % 12 = 12 := by
  decide

/-! ## 3. Uniform Clock on `U₁₂`: Odd-Time Cancellation vs. Even-Time Constructive Doubling -/

/-- For any primitive 12th root `ζ ∈ ℂ` (`ζ^6 = -1`), at any **odd** integer time `s = 2k + 1`,
the `{5, 7}` and `{1, 11}` uniform-clock shells cancel identically: `A₁ + A₂ = 0`. -/
theorem u12_uniform_clock_cancel_odd {ζ : ℂ} (hζ6 : ζ ^ 6 = -1) (k : ℕ) :
    let s := 2 * k + 1
    (ζ ^ (5 * s) + ζ ^ (7 * s)) + (ζ ^ (1 * s) + ζ ^ (11 * s)) = 0 := by
  intro s
  have hζ12 : ζ ^ 12 = 1 := by
    calc ζ ^ 12 = (ζ ^ 6) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hζ6]
      _ = 1 := by norm_num
  have h11 : ζ ^ (11 * s) = -ζ ^ (5 * s) := by
    have heq : 11 * s = 5 * s + 6 * (2 * k + 1) := by omega
    rw [heq, pow_add, pow_mul ζ 6, hζ6]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  have h7 : ζ ^ (7 * s) = -ζ ^ (1 * s) := by
    have heq : 7 * s = 1 * s + 6 * (2 * k + 1) := by omega
    rw [heq, pow_add, pow_mul ζ 6, hζ6]
    have hpow : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow]; ring
  have _ := hζ12
  rw [h11, h7]
  ring

/-- For any primitive 12th root `ζ ∈ ℂ` (`ζ^6 = -1`), at any **even** integer time `s = 2k`,
the `{5, 7}` and `{1, 11}` uniform-clock shells are **equal** (`A₁ = A₂`), giving constructive
doubling `E_joint = 2 * E_sep` instead of cancellation. -/
theorem u12_uniform_clock_equal_even {ζ : ℂ} (hζ6 : ζ ^ 6 = -1) (k : ℕ) :
    let s := 2 * k
    ζ ^ (5 * s) + ζ ^ (7 * s) = ζ ^ (1 * s) + ζ ^ (11 * s) := by
  intro s
  have h11 : ζ ^ (11 * s) = ζ ^ (5 * s) := by
    have heq : 11 * s = 5 * s + 6 * (2 * k) := by omega
    rw [heq, pow_add, pow_mul ζ 6, hζ6]
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, mul_one]
  have h7 : ζ ^ (7 * s) = ζ ^ (1 * s) := by
    have heq : 7 * s = 1 * s + 6 * (2 * k) := by omega
    rw [heq, pow_add, pow_mul ζ 6, hζ6]
    have hpow : (-1 : ℂ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, mul_one]
  rw [h11, h7, add_comm]

end RamanujanShells
