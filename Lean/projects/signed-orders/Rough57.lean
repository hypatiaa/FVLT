import Wheel57
open Finset ArithmeticFunction Wheel57
namespace Rough57
noncomputable section
def primorial (y : ℕ) := ∏ p ∈ range (y+1) with Nat.Prime p, p
def survivors (x y : ℕ) := (Ioc 0 x).filter (fun n => Nat.Prime n ∧ y < n)

lemma excluded (p y : ℕ) (hp : Nat.Prime p) (hle : p ≤ y) : p ∣ primorial y :=
  dvd_prod_of_mem (fun n => n) (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)

lemma included (p y : ℕ) (hp : Nat.Prime p) (hlt : y < p) : p.Coprime (primorial y) := by
  unfold primorial
  apply Nat.Coprime.prod_right
  intro q hq
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  rw [mem_range] at hq
  exact (Nat.coprime_primes hp h).mpr (by omega)

theorem classify (x y n : ℕ) (hy : Nat.sqrt x ≤ y) (hn : 0 < n) (hb : n ≤ x) :
    w (primorial y) n = (if n = 1 then 1 else 0) -
      (if Nat.Prime n ∧ y < n then 1 else 0) := by
  by_cases h : n = 1
  · subst n; simp [w, Nat.not_prime_one]
  by_cases hp : Nat.Prime n
  · by_cases he : y < n
    · simp [w, included n y hp he, hp, h, he, moebius_apply_prime hp]
    · have c := hp.coprime_iff_not_dvd.not.mpr (not_not.mpr (excluded n y hp (by omega)))
      simp [w,c,h,he]
  · have l : n.minFac ≤ Nat.sqrt x := Nat.le_sqrt.mpr (by
      rw [← pow_two]; exact (Nat.minFac_sq_le_self hn hp).trans hb)
    have c := Nat.not_coprime_of_dvd_of_dvd (Nat.minFac_prime h).one_lt
      (Nat.minFac_dvd n) (excluded n.minFac y (Nat.minFac_prime h) (l.trans hy))
    simp [w,c,h,hp]

theorem rough (x y : ℕ) (hx : 0 < x) (hy : Nat.sqrt x ≤ y) :
    M (primorial y) x = 1 - ((survivors x y).card : ℤ) := by
  unfold M
  rw [sum_congr rfl (fun n hn => classify x y n hy (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2)]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  have e : (Ioc 0 x).filter (fun n => n = 1) = {1} := by
    ext n; simp only [mem_filter, mem_Ioc, mem_singleton]; omega
  rw [e]
  simp [survivors]

#print axioms rough
end
end Rough57
