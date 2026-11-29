import OrdDvd

noncomputable section

namespace Ratioque.ConductorBridge

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

private def squareAF : ArithmeticFunction ℝ := (ArithmeticFunction.pow 2 : ArithmeticFunction ℕ)

private def jordan : ArithmeticFunction ℝ :=
  squareAF.pmul (prodPrimeFactors fun p => 1 - 1 / (p : ℝ)^2)

private theorem squareAF_apply (n : ℕ) : squareAF n = (n : ℝ)^2 := by
  simp [squareAF]

private theorem jordan_apply (n : ℕ) (hn : n ≠ 0) :
    jordan n = (n : ℝ)^2 * RHConnections.CoherentEnergyBounds.j n := by
  rw [jordan, pmul_apply, squareAF_apply, prodPrimeFactors_apply hn]
  rfl

/-- Summing the order-two Jordan totient over the divisors recovers the square. -/
private theorem sum_jordan (n : ℕ) : ∑ d ∈ n.divisors, jordan d = (n : ℝ)^2 := by
  have hs : squareAF.IsMultiplicative := isMultiplicative_pow.natCast
  have hj : jordan.IsMultiplicative := hs.pmul (.prodPrimeFactors _)
  have hm : (jordan * (ζ : ArithmeticFunction ℝ)) = squareAF := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (hj.mul isMultiplicative_zeta.natCast)
      _ hs).2
    intro p k hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, squareAF_apply]
    induction k with
    | zero => simp [hj.1]
    | succ k ih =>
      rw [sum_range_succ, ih, jordan_apply _ (pow_ne_zero _ hp.ne_zero)]
      rw [RHConnections.CoherentEnergyBounds.j,
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, prod_singleton]
      push_cast
      rw [pow_succ]
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp
      ring
  rw [← coe_mul_zeta_apply, hm, squareAF_apply]

private def countOrder (L q : ℕ) : ℝ :=
  ∑ k₁ ∈ range L, ∑ k₂ ∈ range L, if ord2 L k₁ k₂ = q then 1 else 0

private theorem sum_multiples (L b : ℕ) (hb : b ∣ L) :
    (∑ k ∈ range L, if b ∣ k then (1 : ℝ) else 0) = (L / b : ℕ) := by
  let f : ℕ → ℝ := fun k => if b ∣ k then 1 else 0
  have h := (sum_range_succ f L).symm.trans (sum_range_succ' f L)
  have h' : (∑ k ∈ range L, f k) = ∑ k ∈ range L, f (k + 1) := by
    rw [show f L = 1 from ite_eq_left hb, show f 0 = 1 from ite_eq_left (dvd_zero _)] at h
    linarith
  change (∑ k ∈ range L, f k) = _
  rw [h']
  simpa [f, sum_boole] using congrArg (fun m : ℕ => (m : ℝ)) (Nat.card_multiples L b)

/-- Both coordinates of a frequency killed by `q` independently have `q` choices. -/
private theorem sum_countOrder (L q : ℕ) (hL : 0 < L) (hq : q ∣ L) :
    ∑ d ∈ q.divisors, countOrder L d = (q : ℝ)^2 := by
  have hq0 := (Nat.pos_of_dvd_of_pos hq hL).ne'
  have h1 : (∑ k ∈ range L, if ordZ L k ∣ q then (1 : ℝ) else 0) = q := by
    simp_rw [ordZ_dvd_iff L _ q hL hq]
    rw [sum_multiples L _ (Nat.div_dvd_of_dvd hq), Nat.div_div_self hq hL.ne']
  unfold countOrder
  rw [sum_comm]
  calc
    _ = ∑ k₁ ∈ range L, ∑ k₂ ∈ range L,
        (if ordZ L k₁ ∣ q then (1 : ℝ) else 0) *
        (if ordZ L k₂ ∣ q then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro k₁ _
      rw [sum_comm]
      apply sum_congr rfl
      intro k₂ _
      rw [Finset.sum_ite_eq q.divisors (ord2 L k₁ k₂) (fun _ => (1 : ℝ))]
      simp only [Nat.mem_divisors, ord2, Nat.lcm_dvd_iff]
      split_ifs <;> simp_all
    _ = (q : ℝ)^2 := by simp_rw [← mul_sum, h1, ← sum_mul, h1, sq]

/-- The exact-order frequencies in the square torus have the order-two Jordan count. -/
theorem order_count (L q : ℕ) (hL : 0 < L) (hq : q ∣ L) :
    (∑ k₁ ∈ range L, ∑ k₂ ∈ range L, (if ord2 L k₁ k₂ = q then (1 : ℝ) else 0)) =
      (q : ℝ)^2 * RHConnections.CoherentEnergyBounds.j q := by
  have hqpos := Nat.pos_of_dvd_of_pos hq hL
  let S : Set ℕ := {n | n ∣ L}
  have hS : ∀ m n, m ∣ n → n ∈ S → m ∈ S := fun _ _ h₁ h₂ => h₁.trans h₂
  have hc := (sum_eq_iff_sum_mul_moebius_eq_on (f := countOrder L)
    (g := fun n => (n : ℝ)^2) S hS).mp (fun n _ hn => sum_countOrder L n hL hn) q hqpos hq
  have hj := (sum_eq_iff_sum_mul_moebius_eq_on (f := jordan)
    (g := fun n => (n : ℝ)^2) S hS).mp (fun n _ _ => sum_jordan n) q hqpos hq
  exact hc.symm.trans (hj.trans (jordan_apply q hqpos.ne'))

end Ratioque.ConductorBridge

end
