import FourierHelix
import PanelOrbit
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset FourierHelix

namespace SeifertPen

/-! ## 1. Synchronized Equal-Time Hopf Coincidence Is Constructive, Not Cancelling -/

/-- At any synchronized pen time `s` where mirror Seifert offsets `+c` and `-c`
share the same projected Fourier/Hopf phase (`phase (c*(t₂*s/N)) = phase (-c*(t₂*s/N))`),
two equal-weight teeth (`ρ ≠ 0`) add constructively to `2 * tooth ≠ 0`. -/
theorem hopf_equal_time_coincidence_constructive
    {N : ℝ} (hN : N ≠ 0) {t₁ t₂ ρ s c : ℝ} (hρ : ρ ≠ 0)
    (hcoinc : phase (c * (t₂ * s / N)) = phase (-c * (t₂ * s / N))) :
    tooth N t₁ t₂ ρ s c + tooth N t₁ t₂ ρ s (-c) = 2 * tooth N t₁ t₂ ρ s c ∧
    tooth N t₁ t₂ ρ s c + tooth N t₁ t₂ ρ s (-c) ≠ 0 := by
  have heq : tooth N t₁ t₂ ρ s (-c) = tooth N t₁ t₂ ρ s c := by
    rw [split_tooth hN, split_tooth hN, ← hcoinc]
  have hsum : tooth N t₁ t₂ ρ s c + tooth N t₁ t₂ ρ s (-c) = 2 * tooth N t₁ t₂ ρ s c := by
    rw [heq]; ring
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hphase_ne : phase (label N t₁ t₂ c * s / N) ≠ 0 := Complex.exp_ne_zero _
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  have htooth_ne : tooth N t₁ t₂ ρ s c ≠ 0 := mul_ne_zero hρc hphase_ne
  exact mul_ne_zero (by norm_num) htooth_ne

/-! ## 2. Genuine Pen Weights: Opposite Phases vs. Opposite Coefficients -/

/-- Opposite phases (`u` and `-u`, `u ≠ 0`) with unequal genuine pen weights (`w₁ ≠ w₂`)
NEVER cancel. -/
theorem opposite_phase_unequal_weight_nonzero {w₁ w₂ : ℝ} (hw : w₁ ≠ w₂) {u : ℂ} (hu : u ≠ 0) :
    (w₁ : ℂ) * u + (w₂ : ℂ) * (-u) ≠ 0 := by
  have hfac : (w₁ : ℂ) * u + (w₂ : ℂ) * (-u) = ((w₁ - w₂ : ℝ) : ℂ) * u := by
    push_cast; ring
  rw [hfac]
  have hdiff : ((w₁ - w₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hw)
  exact mul_ne_zero hdiff hu

/-- Opposite arithmetic coefficients (`+ρ` and `-ρ`, `ρ ≠ 0`) cancel if and only if
the two projected phases coincide identically (`z₁ = z₂`). -/
theorem opposite_coeff_cancels_iff_equal_phase {ρ : ℝ} (hρ : ρ ≠ 0) (z₁ z₂ : ℂ) :
    (ρ : ℂ) * z₁ + (-(ρ : ℂ)) * z₂ = 0 ↔ z₁ = z₂ := by
  have hfac : (ρ : ℂ) * z₁ + (-(ρ : ℂ)) * z₂ = (ρ : ℂ) * (z₁ - z₂) := by ring
  rw [hfac, mul_eq_zero]
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  simp [hρc, sub_eq_zero]

/-! ## 3. Exact Panel A2 Side-Weight Formula & Counterexample (`1/3` vs `2/3`) -/

/-- For any even numerator `a` (`2 ∣ a`), sign `σ : ℤ`, and multiplicity `h : ℕ`,
all `h` visits to reduced address `a/b` carry the same side `σ`, giving total balance `σ * h`. -/
theorem panel_a2_side_sum_even_a {a : ℕ} (ha : 2 ∣ a) (σ : ℤ) (h : ℕ) :
    ∑ l ∈ Icc 1 h, σ * (-1 : ℤ) ^ (l * a) = σ * (h : ℤ) := by
  obtain ⟨k, rfl⟩ := ha
  have hterm : ∀ l ∈ Icc 1 h, σ * (-1 : ℤ) ^ (l * (2 * k)) = σ := by
    intro l _
    have hexp : l * (2 * k) = 2 * (l * k) := by ring
    rw [hexp, pow_mul]
    norm_num
  rw [sum_congr rfl hterm, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

/-- Concrete Panel A2 counterexamples: at `Q = 12` (`h = 4`), `1/3` cancels to `0` while `2/3`
has balance `4`; at `Q = 9` (`h = 3`), even odd numerator `1/3` leaves balance `-1`. -/
theorem panel_a2_counterexample_1_3_vs_2_3 :
    (∑ l ∈ Icc 1 4, (-1 : ℤ) ^ (l * 1) = 0) ∧
    (∑ l ∈ Icc 1 4, (-1 : ℤ) ^ (l * 2) = 4) ∧
    (∑ l ∈ Icc 1 3, (-1 : ℤ) ^ (l * 1) = -1) := by
  decide

/-! ## 4. Disjoint No-Reuse Matching Lower Bound on Admissible Sets -/

/-- Any disjoint zero-sum matched subset `M ⊆ A` preserves the signed sum on `A \ M`;
when all admissible weights satisfy `|w e| ≤ 1`, at least `|∑_{e ∈ A} w e|` elements remain unmatched. -/
theorem disjoint_opp_matching_unmatched_lower_bound {A M : Finset ℕ} {w : ℕ → ℤ}
    (hMA : M ⊆ A) (hM0 : ∑ e ∈ M, w e = 0) (hunit : ∀ e ∈ A, |w e| ≤ 1) :
    ∑ e ∈ A \ M, w e = ∑ e ∈ A, w e ∧
    |∑ e ∈ A, w e| ≤ ((A \ M).card : ℤ) := by
  have hsplit : ∑ e ∈ A \ M, w e + ∑ e ∈ M, w e = ∑ e ∈ A, w e := sum_sdiff hMA
  have hrem : ∑ e ∈ A \ M, w e = ∑ e ∈ A, w e := by linarith
  refine ⟨hrem, ?_⟩
  rw [← hrem]
  calc |∑ e ∈ A \ M, w e|
      ≤ ∑ e ∈ A \ M, |w e| := abs_sum_le_sum_abs w (A \ M)
    _ ≤ ∑ _e ∈ A \ M, (1 : ℤ) := sum_le_sum (fun e he => hunit e (sdiff_subset he))
    _ = ((A \ M).card : ℤ) := by simp

end SeifertPen
