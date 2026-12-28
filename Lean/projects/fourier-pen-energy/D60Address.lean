import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
open scoped Classical

namespace D60Address

/-! ## 1. Exact `WindCap` `signedPairs`, `pairSplit`, and `exactLoss` Identities -/

/-- Ordered distinct pair product sum: `signedPairs S w = (∑ w)² - ∑ w²`. -/
def signedPairs (S : Finset ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ S.erase a, w a * w b

/-- Shared-factor ordered distinct pairs (`1 < gcd a b`). -/
def sharedPairs (S : Finset ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ (S.erase a).filter (fun b => 1 < Nat.gcd a b), w a * w b

/-- Coprime ordered distinct pairs (`gcd a b = 1`). -/
def coprimePairs (S : Finset ℕ) (w : ℕ → ℤ) : ℤ :=
  ∑ a ∈ S, ∑ b ∈ (S.erase a).filter (fun b => ¬ 1 < Nat.gcd a b), w a * w b

/-- Exact endpoint vs. ordered pair product identity: `(∑ w)² = ∑ w² + signedPairs`. -/
theorem endpoint_vs_signedPairs (S : Finset ℕ) (w : ℕ → ℤ) :
    (∑ a ∈ S, w a) ^ 2 = (∑ a ∈ S, (w a) ^ 2) + signedPairs S w := by
  unfold signedPairs
  rw [sq, sum_mul_sum]
  have hsplit : ∀ a ∈ S, ∑ b ∈ S, w a * w b = (w a) ^ 2 + ∑ b ∈ S.erase a, w a * w b := by
    intro a ha
    rw [← add_sum_erase S (fun b => w a * w b) ha, sq]
  rw [sum_congr rfl hsplit, sum_add_distrib]

/-- Exact `pairSplit`: `signedPairs = sharedPairs + coprimePairs`. -/
theorem pairSplit_exact (S : Finset ℕ) (w : ℕ → ℤ) :
    signedPairs S w = sharedPairs S w + coprimePairs S w := by
  unfold signedPairs sharedPairs coprimePairs
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun a _ => ?_)
  exact (sum_filter_add_sum_filter_not (S.erase a) (fun b => 1 < Nat.gcd a b) (fun b => w a * w b)).symm

/-- Exact witness for `WindCap` `x = 3334, row d = 35, clock = 6`:
`S = {83, 85, 89, 91, 95}`, signs `{-1, +1, -1, +1, +1}`, giving
`sum = 1`, `signedPairs = -4`, `sharedPairs = +2`, `coprimePairs = -6`,
and `exactLoss = |+2| + |-6| - |-4| = 4`. -/
def w3334 (e : ℕ) : ℤ :=
  if e = 83 ∨ e = 89 then -1 else if e = 85 ∨ e = 91 ∨ e = 95 then 1 else 0

theorem witness_3334_row35_clock6 :
    let S : Finset ℕ := {83, 85, 89, 91, 95}
    (∑ a ∈ S, w3334 a) = 1 ∧
    signedPairs S w3334 = -4 ∧
    sharedPairs S w3334 = 2 ∧
    coprimePairs S w3334 = -6 ∧
    (|sharedPairs S w3334| + |coprimePairs S w3334| - |signedPairs S w3334|) = 4 := by
  decide

/-! ## 2. Exact Finiteness Obstruction for Same-Address Collisions at Fixed Wheel `W` -/

/-- If two distinct positive integers `e₁ = m * d₁` and `e₂ = m * d₂` share the same rough order `m`
and satisfy the fractional-address congruence `d₁ ≡ d₂ [MOD m]` with smooth parts `1 ≤ d₁, d₂ ≤ W`,
then BOTH `e₁ ≤ W * W` and `e₂ ≤ W * W`. -/
theorem same_address_bounded_by_wheel_sq {W m d₁ d₂ : ℕ}
    (hd₁_pos : 1 ≤ d₁) (hd₂_pos : 1 ≤ d₂)
    (hd₁_le : d₁ ≤ W) (hd₂_le : d₂ ≤ W)
    (hne : d₁ ≠ d₂) (hcong : d₁ ≡ d₂ [MOD m]) :
    m * d₁ ≤ W * W ∧ m * d₂ ≤ W * W := by
  have hm_le_W : m ≤ W := by
    by_cases hm1 : m = 1
    · omega
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdvd : m ∣ d₂ - d₁ := (Nat.modEq_iff_dvd' hlt.le).mp hcong
        have hpos : 0 < d₂ - d₁ := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hdvd : m ∣ d₁ - d₂ := (Nat.modEq_iff_dvd' hgt.le).mp hcong.symm
        have hpos : 0 < d₁ - d₂ := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
  exact ⟨Nat.mul_le_mul hm_le_W hd₁_le, Nat.mul_le_mul hm_le_W hd₂_le⟩

/-- Unconditional vanishing theorem: for any fixed wheel bound `W ≥ 1` and any cutoff `X ≥ 2 * W²`,
there are ZERO distinct pairs `(m*d₁, m*d₂)` in the dyadic band `(X/2, X]` sharing the same
rough order `m` and fractional-address congruence `d₁ ≡ d₂ [MOD m]` with `1 ≤ d₁, d₂ ≤ W`. -/
theorem no_same_address_collisions_above_2Wsq {X W m d₁ d₂ : ℕ}
    (hX : 2 * (W * W) ≤ X)
    (hd₁_pos : 1 ≤ d₁) (hd₂_pos : 1 ≤ d₂)
    (hd₁_le : d₁ ≤ W) (hd₂_le : d₂ ≤ W)
    (hlo₁ : X / 2 < m * d₁) (hcong : d₁ ≡ d₂ [MOD m]) :
    d₁ = d₂ := by
  by_contra hne
  have hbd := (same_address_bounded_by_wheel_sq hd₁_pos hd₂_pos hd₁_le hd₂_le hne hcong).1
  omega

end D60Address
