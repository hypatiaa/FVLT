import D54Sectors
open Finset CommonFibre50 D54Sectors ArithmeticFunction
namespace Jump55
lemma pred_div {a b : ℕ} (h : ¬b ∣ a) : (a-1)/b = a/b := by
  have hmod : a % b ≠ 0 := fun he => h (Nat.dvd_of_mod_eq_zero he)
  have h1 := Nat.mod_add_div a b
  by_cases hb : b = 0
  · simp [hb]
  apply Nat.div_eq_of_lt_le
  · rw [mul_comm]; omega
  · rw [add_mul,one_mul,mul_comm (a/b)]
    have := Nat.mod_lt a (show 0 < b by omega)
    omega

theorem large_jump {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) :
    V_large (p*p) - V_large (p*p-1) = V (p-1) := by
  have hpp : p < p*p := by nlinarith
  have h25 : 25 ≤ p*p := by nlinarith
  have hsq : 9 ≤ p*p-1 := by omega
  have hdiv : (p*p-1)/p = p-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, one_mul]; omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]; omega
  have hs : (p*p-1).sqrt = p-1 := by
    have hl := Nat.sqrt_lt.mpr (show p*p-1 < p*p by omega)
    have hu := Nat.le_sqrt.mpr (show (p-1)*(p-1) ≤ p*p-1 by
      rw [Nat.sub_mul,one_mul,Nat.mul_sub,mul_one]; omega)
    omega
  have hnot : p ∉ largePrimes (p*p) := by simp [largePrimes,Nat.sqrt_eq]
  have hneq (q : ℕ) (hq : q.Prime) : q ≠ p*p := by
    intro he
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (show p ∣ q by rw [he]; exact dvd_mul_right _ _)
    nlinarith
  have hset : largePrimes (p*p-1) = insert p (largePrimes (p*p)) := by
    ext q
    simp only [largePrimes,mem_filter,mem_Ioc,mem_insert,hs,Nat.sqrt_eq]
    by_cases hq : q.Prime
    · have := hneq q hq
      simp only [hq,and_true]; omega
    · have hn : q ≠ p := by rintro rfl; contradiction
      tauto
  rw [V_large_eq_neg_sum_primes (by omega : 9 ≤ p*p),V_large_eq_neg_sum_primes hsq,
    hset,sum_insert hnot,hdiv]
  have he : ∑ q ∈ largePrimes (p*p), V ((p*p-1)/q) =
      ∑ q ∈ largePrimes (p*p), V (p*p/q) := by
    apply sum_congr rfl
    intro q hq
    obtain ⟨hi,hpr⟩ := mem_filter.mp hq
    have hgt := (mem_Ioc.mp hi).1
    rw [Nat.sqrt_eq] at hgt
    have hn : ¬ q ∣ p := fun hd => (not_le_of_gt hgt) (Nat.le_of_dvd hp.pos hd)
    rw [pred_div (hpr.not_dvd_mul hn hn)]
  rw [he]
  omega
theorem smooth_jump {p : ℕ} (hp : p.Prime) (h : 5 ≤ p) :
    V_smooth (p*p) - V_smooth (p*p-1) = -V (p-1) := by
  have hb : band (p*p) = band (p*p-1) := by
    have h2 := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    have hodd : (p*p)%2 = 1 := by rw [Nat.mul_mod,h2]
    have hhalf : (p*p-1)/2 = (p*p)/2 := pred_div (fun hd => by
      have := Nat.mod_eq_zero_of_dvd hd
      omega)
    ext n
    simp only [band,mem_filter,mem_Ioc,hhalf]
    by_cases he : n = p*p
    · subst n
      have hn : ¬ Squarefree (p*p) := fun hs => hp.ne_one (Nat.isUnit_iff.mp (hs p (dvd_refl _)))
      simp [hn]
    · have heq : n ≤ p*p-1 ↔ n ≤ p*p := by omega
      rw [heq]
  have hv : V (p*p) = V (p*p-1) := by unfold V; rw [hb]
  rw [V_eq_Vsmooth_add_Vlarge,V_eq_Vsmooth_add_Vlarge (p*p-1)] at hv
  have := large_jump hp h
  omega
#print axioms smooth_jump
#print axioms large_jump
end Jump55
