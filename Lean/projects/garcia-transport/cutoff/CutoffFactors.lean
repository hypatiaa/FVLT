import Height

namespace AtlasPairs
open Finset

theorem cutoff_pi_square : Real.pi^2 < 10 := by
  nlinarith [Real.pi_pos, Real.pi_lt_d2]

theorem ten_factors_below_primorial {m : ℕ} (hm : 0 < m) (h : m < 200560490130) :
    m.primeFactors.card ≤ 10 := by
  let P : Finset ℕ := {2,3,5,7,11,13,17,19,23,29}
  let S := m.primeFactors
  let A := S.filter (· < 31)
  have ha : A ⊆ S := filter_subset _ _
  have hp : A ⊆ P := by
    have small : ∀ i : Fin 31, i.val.Prime → i.val ∈ P := by decide
    intro p hpa
    obtain ⟨hs,hl⟩ := mem_filter.mp hpa
    exact small ⟨p,hl⟩ (Nat.prime_of_mem_primeFactors hs)
  have large : 31^(S \ A).card ≤ ∏ p ∈ S \ A, p := by
    rw [← prod_const]
    apply prod_le_prod 
    intro p hps
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hps
    exact le_of_not_gt fun lt => hn (mem_filter.mpr ⟨hs,lt⟩)
  have missing : (∏ p ∈ P \ A, p) ≤ 31^(P \ A).card := by
    rw [← prod_const]
    apply prod_le_prod
    intro p hpm
    have he := (mem_sdiff.mp hpm).1
    simp only [P,mem_insert,mem_singleton] at he
    omega
  have cardP : P.card = 10 := by decide
  have prodP : (∏ p ∈ P, p) = 6469693230 := by decide
  change S.card ≤ 10
  by_contra! hg
  have cnt : (P \ A).card + 1 ≤ (S \ A).card := by
    have := card_le_card hp
    rw [card_sdiff_of_subset hp,card_sdiff_of_subset ha]
    omega
  have big : 31 * (∏ p ∈ P \ A, p) ≤ ∏ p ∈ S \ A, p := by
    calc
      _ ≤ 31 * 31^(P \ A).card := Nat.mul_le_mul_left _ missing
      _ = 31^((P \ A).card+1) := by rw [pow_succ,mul_comm]
      _ ≤ 31^(S \ A).card := Nat.pow_le_pow_right (by decide) cnt
      _ ≤ _ := large
  have hb := Nat.mul_le_mul_right (∏ p ∈ A, p) big
  rw [mul_assoc,prod_sdiff hp,prod_sdiff ha,prodP] at hb
  exact (not_le_of_gt h) (hb.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)))

theorem cutoff_factor_cap : ∀ b ∈ Icc 1 (92149:ℕ), ∀ a ∈ Ico 1 b,
    (2:ℝ)^(6*a*b).primeFactors.card ≤ 1024 := by
  intro b hb a ha
  obtain ⟨bl,bu⟩ := mem_Icc.mp hb
  obtain ⟨al,au⟩ := mem_Ico.mp ha
  have h : 6*a*b < 200560490130 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (au.le.trans bu)) bu) (by decide)
  calc
    _ ≤ (2:ℝ)^10 := pow_le_pow_right₀ (by norm_num) (ten_factors_below_primorial (by positivity) h)
    _ = _ := by norm_num

end AtlasPairs

