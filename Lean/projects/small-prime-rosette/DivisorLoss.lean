import Mathlib

namespace RosetteTail
open Finset Filter
/-- Elementary subpower divisor bound, uniform in all positive integers. -/
theorem divisor_power_bound {a : ℝ} (ha : 0 < a) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, n ≠ 0 → (n.divisors.card : ℝ) ≤ K*(n:ℝ)^a := by
  have grows : Tendsto (fun p : ℕ => (p:ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨B,hB⟩ := eventually_atTop.1 (grows.eventually_ge_atTop 2)
  let D := max 1 (((2:ℝ)^a-1)⁻¹)
  have hD : 1 ≤ D := le_max_left _ _
  have ht : 0 < (2:ℝ)^a-1 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) ha)
  have hd : 1 ≤ D*((2:ℝ)^a-1) := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 (((2:ℝ)^a-1)⁻¹)) ht.le
    simpa [D,ne_of_gt ht] using h
  refine ⟨D^B,one_le_pow₀ hD,?_⟩
  intro n hn
  let g (p : ℕ) := if p < B then D else 1
  have hentry (p : ℕ) (hp : p ∈ n.primeFactors) :
      ((n.factorization p + 1 : ℕ):ℝ) ≤ g p * ((p:ℝ)^a)^(n.factorization p) := by
    have pp : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpa := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤2) (show (2:ℝ)≤p by exact_mod_cast pp) ha.le
    have bern := one_add_mul_sub_le_pow (show (-1:ℝ) ≤ (p:ℝ)^a by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) a]) (n.factorization p)
    push_cast
    by_cases hsmall : p < B
    · simp only [g,ite_eq_left hsmall]
      have hterm : 1 ≤ D*((p:ℝ)^a-1) :=
        hd.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      have H := mul_le_mul_of_nonneg_left bern (show 0 ≤ D by linarith)
      have J := mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg (n.factorization p) : (0:ℝ)≤_)
      nlinarith only [H,J,hD]
    · simp only [g,ite_eq_right hsmall,one_mul]
      have big := hB p (by omega)
      have J := mul_nonneg (Nat.cast_nonneg (n.factorization p) : (0:ℝ)≤_) (sub_nonneg.mpr big)
      linarith
  have hg : ∏ p ∈ n.primeFactors, g p ≤ D^B := by
    have hsub : n.primeFactors.filter (· < B) ⊆ range B := by intro i hi; simpa using (mem_filter.mp hi).2
    calc
      _ = ∏ p ∈ n.primeFactors.filter (· < B), D := by rw [prod_filter]
      _ = D^(n.primeFactors.filter (· < B)).card := by simp
      _ ≤ D^B := pow_le_pow_right₀ hD (by simpa using card_le_card hsub)
  have prod_id : ∀ s : Finset ℕ,
      (∏ p ∈ s, ((p:ℝ)^a)^(n.factorization p)) =
      ((∏ p ∈ s, (p:ℝ)^(n.factorization p))^a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s h ih =>
      rw [prod_insert h,prod_insert h,Real.mul_rpow (by positivity) (by positivity),ih]
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity),mul_comm a]
  have hpowers : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)) = (n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn, Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (g p * ((p:ℝ)^a)^(n.factorization p)) :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hentry
    _ = (∏ p ∈ n.primeFactors, g p)*(n:ℝ)^a := by rw [prod_mul_distrib,prod_id,hpowers]
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (by positivity)

end RosetteTail
