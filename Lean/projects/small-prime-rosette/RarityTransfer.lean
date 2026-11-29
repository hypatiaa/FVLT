import TailBounds
open Filter
namespace RosetteTail

theorem rarity_transfer {p q : ℕ → ℝ → ℝ} {L b : ℝ} (hL : 0 ≤ L) (hb : 0 < b)
    (h : ∀ᶠ X : ℕ in atTop, ∀ T, |p X T-q X T| ≤ L*(X:ℝ)^(-b)) :
    PolynomialRarity p ↔ PolynomialRarity q := by
  have step (f g : ℕ → ℝ → ℝ)
      (he : ∀ᶠ X : ℕ in atTop, ∀ T, g X T-f X T ≤ L*(X:ℝ)^(-b))
      (hf : PolynomialRarity f) : PolynomialRarity g := by
    intro ε hε
    obtain ⟨c,hc,K,hK,hf⟩ := hf ε hε
    refine ⟨min c b,lt_min hc hb,K+L,by linarith,?_⟩
    filter_upwards [he,hf,eventually_ge_atTop 1] with X he hf hX
    have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
    have f1 := Real.rpow_le_rpow_of_exponent_le x (neg_le_neg (min_le_left c b))
    have f2 := Real.rpow_le_rpow_of_exponent_le x (neg_le_neg (min_le_right c b))
    have a := he ((X:ℝ)^(1+ε))
    linarith [mul_le_mul_of_nonneg_left f1 hK.le, mul_le_mul_of_nonneg_left f2 hL]
  constructor
  · apply step
    filter_upwards [h] with X h T
    have hh := (neg_le_abs (p X T-q X T)).trans (h T)
    linarith
  · apply step
    filter_upwards [h] with X h T
    exact (le_abs_self _).trans (h T)

theorem log_two_le_four_quarter {X : ℕ} (hX : 1 ≤ X) :
    (Nat.log 2 X : ℝ) ≤ 4*(X:ℝ)^(1/4:ℝ) := by
  let k := Nat.log 2 X
  have hn : 2^k ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hl : k/4+1 ≤ 2^(k/4) := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have hpow : (2^(k/4))^4 ≤ X := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k/4*4 ≤ k)).trans hn
  have hc : (2^(k/4):ℝ)^4 ≤ (X:ℝ) := by exact_mod_cast hpow
  have hroot := Real.rpow_le_rpow (by positivity) hc (by norm_num : (0:ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast (2^(k/4):ℝ) 4, ← Real.rpow_mul (by positivity)] at hroot
  norm_num at hroot
  have hc' : (k:ℝ) ≤ 4*(2:ℝ)^(k/4) := by exact_mod_cast (show k ≤ 4*2^(k/4) by omega)
  exact hc'.trans (mul_le_mul_of_nonneg_left hroot (by norm_num))

theorem twice_bandwidth_power {X : ℕ} (hX : 1≤X) :
    2*(2*(X:ℝ)^(-(2/3:ℝ))+(Nat.log 2 X:ℝ)*(X:ℝ)^(-(3/4:ℝ))) ≤
      12*(X:ℝ)^(-(1/2:ℝ)) := by
  have x : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have xp : 0 < (X:ℝ) := by linarith
  have h1 := Real.rpow_le_rpow_of_exponent_le x (by norm_num : -(2/3:ℝ) ≤ -(1/2))
  have h2 := mul_le_mul_of_nonneg_right (log_two_le_four_quarter hX)
    (by positivity : 0 ≤ (X:ℝ)^(-(3/4:ℝ)))
  rw [mul_assoc, ← Real.rpow_add xp, show 1/4+ -(3/4:ℝ) = -(1/2) by norm_num] at h2
  linarith

end RosetteTail
