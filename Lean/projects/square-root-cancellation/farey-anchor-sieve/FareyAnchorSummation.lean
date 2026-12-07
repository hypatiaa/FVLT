import FareyAnchorAnalytic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Arithmetic majorants for the grouped Farey-anchor terms.  -/

open Finset

namespace FareyAnchorSieve

theorem two_pow_card_primeFactors_le_card_divisors {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn.ne', ← prod_const]
  apply prod_le_prod'
  intro p hp
  have hn₀ := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  omega

theorem totient_ratio_le_divisors {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / (n.totient : ℝ) ≤ n.divisors.card := by
  have hprod : (∏ p ∈ n.primeFactors, p) ≤ 2 ^ n.primeFactors.card *
      ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hnat : n ≤ n.divisors.card * n.totient := by
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      n * ∏ p ∈ n.primeFactors, (p - 1) = n.totient * ∏ p ∈ n.primeFactors, p :=
        (Nat.totient_mul_prod_primeFactors n).symm
      _ ≤ n.totient * (2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hprod
      _ ≤ n.totient * (n.divisors.card * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_pow_card_primeFactors_le_card_divisors hn))
      _ = (n.divisors.card * n.totient) * ∏ p ∈ n.primeFactors, (p - 1) := by ac_rfl
  apply (div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hn)).mpr
  exact_mod_cast hnat

theorem log_twice_le_rpow {η x : ℝ} (hη : 0 < η) (hx : 0 < x) :
    Real.log (2 * x) ≤ ((2 : ℝ)^η / η) * x^η := by
  have hz : 0 < 2 * x := by positivity
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz η)
  rw [Real.log_rpow hz] at h
  rw [show ((2 : ℝ)^η / η) * x^η = ((2 : ℝ)^η * x^η) / η by ring,
    ← Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hx.le, le_div_iff₀ hη]
  linarith

/-- A single conductorial block after inverse-conductor weighting. Here `K` is the
coefficient of the length in the primitive sieve, and `C` bounds its input energy. -/
theorem grouped_term_le {δ K C : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    {N g h d : ℕ} (hg : 0 < g) (hh : 0 < h)
    {E : ℝ} (hE : E ≤ C * (((N/g)/d : ℕ) : ℝ)^(1 + δ)) :
    ((2 * ((N / (g*h) : ℕ) : ℝ) + K * (((N/g)/d : ℕ) : ℝ)) * E) / (h : ℝ)^2 ≤
      ((2 + K) * C * ((N : ℝ)^2 * (N : ℝ)^δ)) *
        (1 / (g : ℝ)^2 * (1 / (h : ℝ)^2)) := by
  let Q : ℝ := (N / (g*h) : ℕ)
  let Z : ℝ := ((N/g)/d : ℕ)
  let X : ℝ := (N : ℝ) / (g : ℝ)
  have hg' : 0 < (g : ℝ) := by exact_mod_cast hg
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hdiv : (↑(N / g) : ℝ) ≤ X := by
    apply (le_div_iff₀ hg').mpr
    exact_mod_cast Nat.div_mul_le_self N g
  have hQX : Q ≤ X := by
    dsimp [Q]
    rw [← Nat.div_div_eq_div_mul]
    exact (by exact_mod_cast Nat.div_le_self (N / g) h : ((N / g / h : ℕ) : ℝ) ≤ ↑(N/g)).trans hdiv
  have hZX : Z ≤ X := by
    dsimp [Z]
    exact (by exact_mod_cast Nat.div_le_self (N / g) d : ((N / g / d : ℕ) : ℝ) ≤ ↑(N/g)).trans hdiv
  have hZN : Z ≤ (N : ℝ) := by
    dsimp [Z]
    exact_mod_cast (Nat.div_le_self (N / g) d).trans (Nat.div_le_self N g)
  have hZδ := Real.rpow_le_rpow hZ hZN hδ
  have hEZ : Z^(1 + δ) ≤ X * (N : ℝ)^δ := by
    rw [Real.rpow_add_of_nonneg hZ (by norm_num) hδ, Real.rpow_one]
    exact mul_le_mul hZX hZδ (by positivity) hX
  have hAX : 2 * Q + K * Z ≤ (2 + K) * X := by nlinarith
  have hAX₀ : 0 ≤ 2 * Q + K * Z := by positivity
  have hB₀ : 0 ≤ C * (X * (N : ℝ)^δ) := by positivity
  change ((2 * Q + K * Z) * E) / (h : ℝ)^2 ≤ _
  calc
    _ ≤ (((2 + K) * X) * (C * (X * (N : ℝ)^δ))) / (h : ℝ)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      calc
        (2 * Q + K * Z) * E ≤ (2 * Q + K * Z) * (C * (X * (N : ℝ)^δ)) :=
          mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hEZ hC)) hAX₀
        _ ≤ _ := mul_le_mul_of_nonneg_right hAX hB₀
    _ = _ := by dsimp [X]; ring

/-- The sum of grouped bounds is controlled by two convergent p-series. Using a
divisor bound at exponent `1/2` provides a direct finite majorant for the h-sum. -/
theorem grouped_divisor_sum_le {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hDiv : ∀ h : ℕ, 0 < h → (h.divisors.card : ℝ) ≤ D * (h : ℝ)^(1/2 : ℝ))
    (N : ℕ) (group : ℕ → ℕ → ℕ → ℝ)
    (hgroup : ∀ g ∈ Icc 1 N, ∀ h ∈ Icc 1 N, ∀ d ∈ h.divisors,
      group g h d ≤ B * (1 / (g : ℝ)^2 * (1 / (h : ℝ)^2))) :
    (∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, ∑ d ∈ h.divisors, group g h d) ≤
      B * (D * (∑' g : ℕ, 1 / (g : ℝ)^2) * (∑' h : ℕ, 1 / (h : ℝ)^(3/2 : ℝ))) := by
  have hs₂ : Summable (fun g : ℕ => 1 / (g : ℝ)^2) := by
    simpa only [Real.rpow_two] using
      (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 2 by norm_num))
  have hs₃ := Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ) < 3/2 by norm_num)
  have hfinite₂ := hs₂.sum_le_tsum (Icc 1 N) (fun g _ => by positivity)
  have hfinite₃ := hs₃.sum_le_tsum (Icc 1 N) (fun h _ => by positivity)
  have hbound : ∀ h : ℕ, 0 < h → (h.divisors.card : ℝ) * (1 / (h : ℝ)^2) ≤
      D * (1 / (h : ℝ)^(3/2 : ℝ)) := by
    intro h hh
    have hx : 0 < (h : ℝ) := by exact_mod_cast hh
    have hsq : 1 / (h : ℝ)^2 = (h : ℝ)^(-2 : ℝ) := by
      rw [Real.rpow_neg hx.le, Real.rpow_two, one_div]
    have hinv : 1 / (h : ℝ)^(3/2 : ℝ) = (h : ℝ)^(-(3/2 : ℝ)) := by
      rw [Real.rpow_neg hx.le, one_div]
    calc
      _ ≤ (D * (h : ℝ)^(1/2 : ℝ)) * (1 / (h : ℝ)^2) :=
        mul_le_mul_of_nonneg_right (hDiv h hh) (by positivity)
      _ = D * (1 / (h : ℝ)^(3/2 : ℝ)) := by
        rw [hsq, hinv, mul_assoc, ← Real.rpow_add hx]
        congr 2
        norm_num
  let G (g : ℕ) : ℝ := 1 / (g : ℝ)^2
  let H (h : ℕ) : ℝ := 1 / (h : ℝ)^(3/2 : ℝ)
  have hG : 0 ≤ ∑' g : ℕ, G g := tsum_nonneg fun _ => by dsimp [G]; positivity
  have hHfinite : 0 ≤ ∑ h ∈ Icc 1 N, H h := sum_nonneg fun _ _ => by dsimp [H]; positivity
  calc
    _ ≤ ∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, (B * D) * (G g * H h) := by
      apply sum_le_sum
      intro g hg
      apply sum_le_sum
      intro h hh
      calc
        _ ≤ ∑ _ ∈ h.divisors, B * (G g * (1 / (h : ℝ)^2)) :=
          sum_le_sum fun d hd => hgroup g hg h hh d hd
        _ = (B * G g) * ((h.divisors.card : ℝ) * (1 / (h : ℝ)^2)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
        _ ≤ (B * G g) * (D * H h) :=
          mul_le_mul_of_nonneg_left (hbound h (mem_Icc.mp hh).1) (by dsimp [G]; positivity)
        _ = _ := by ring
    _ = (B * D) * ((∑ g ∈ Icc 1 N, G g) * (∑ h ∈ Icc 1 N, H h)) := by
      calc
        _ = ∑ g ∈ Icc 1 N, ((B * D) * G g) * (∑ h ∈ Icc 1 N, H h) := by
          simp_rw [mul_sum, mul_assoc]
        _ = _ := by rw [← sum_mul, ← mul_sum, mul_assoc]
    _ ≤ (B * D) * ((∑' g : ℕ, G g) * (∑' h : ℕ, H h)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hfinite₂ hfinite₃ hHfinite hG) (mul_nonneg hB hD)
    _ = _ := by dsimp [G, H]; ring

/-- The grouped primitive contribution after isolating the inverse-conductor weight. -/
noncomputable def groupedSieveEnergy (S : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ g ∈ Icc 1 N, ∑ h ∈ Icc 1 N, ∑ d ∈ h.divisors,
    (∑ f ∈ Icc 1 (N/(g*h)), S ((N/g)/d) f / (f : ℝ)) / (h : ℝ)^2

/-- Compose the primitive prefix sieve, the coefficient square-sum bound, and
the sum over all three composite-level indices. -/
theorem grouped_sieve_le {δ K C D : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hD : 0 ≤ D)
    (hDiv : ∀ h : ℕ, 0 < h → (h.divisors.card : ℝ) ≤ D * (h : ℝ)^(1/2 : ℝ))
    (E : ℕ → ℝ) (hE₀ : ∀ Z, 0 ≤ E Z) (hE : ∀ Z, E Z ≤ C * (Z : ℝ)^(1 + δ))
    (S : ℕ → ℕ → ℝ)
    (hS : ∀ Z Q : ℕ, (∑ f ∈ Icc 1 Q, S Z f) ≤ ((Q : ℝ)^2 + K * (Z : ℝ)) * E Z)
    (N : ℕ) : groupedSieveEnergy S N ≤
      (((2 + K) * C) * (D * (∑' g : ℕ, 1 / (g : ℝ)^2) *
        (∑' h : ℕ, 1 / (h : ℝ)^(3/2 : ℝ)))) * ((N : ℝ)^2 * (N : ℝ)^δ) := by
  let B := ((2 + K) * C) * ((N : ℝ)^2 * (N : ℝ)^δ)
  unfold groupedSieveEnergy
  refine (grouped_divisor_sum_le (B := B) (by dsimp [B]; positivity) hD hDiv N _ ?_).trans_eq ?_
  · intro g hg h hh d _
    have hprefix := weightedPrefix_le (mul_nonneg hK (Nat.cast_nonneg ((N/g)/d)))
      (hE₀ ((N/g)/d)) (hS ((N/g)/d)) (N/(g*h))
    exact (div_le_div_of_nonneg_right hprefix (sq_nonneg _)).trans
      (grouped_term_le hδ hK hC (mem_Icc.mp hg).1 (mem_Icc.mp hh).1 (hE ((N/g)/d)))
  · dsimp [B]
    ring

end FareyAnchorSieve
