import Mathlib
open Finset
namespace Fiber41

theorem bandUnit {u t a : ℕ} (h : u.Coprime (u+t)) (ha : a ∣ u+t) :
    t.Coprime a := by
  exact Nat.Coprime.of_dvd_right ha (by
    rw [add_comm u t, Nat.coprime_self_add_right]
    exact (Nat.coprime_self_add_right.mp h).symm)

theorem vanish (z : ℂ) (t : ℕ) (hz : z ^ t = 1) (hn : z ≠ 1) :
    (∑ i ∈ range t, z ^ i) = 0 := by
  have e := geom_sum_mul z t
  rw [hz, sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn)

theorem fiber (s : Finset ℕ) (a t B R : ℕ) (ht : 0 < t) (ha : 0 < a)
    (cop : t.Coprime a)
    (supp : ∀ n ∈ s, a*n ≡ B [MOD t] ∧
      a*n ≤ B + R*t*a ∧ B ≤ a*n + R*t*a) :
    s.card ≤ 2*R+1 := by
  rcases s.eq_empty_or_nonempty with h|h
  · simp [h]
  let m := s.min' h
  have hm : m ∈ s := min'_mem _ _
  have mod : ∀ n ∈ s, n % t = m % t := by
    intro n hn
    exact Nat.ModEq.cancel_left_of_coprime cop ((supp n hn).1.trans (supp m hm).1.symm)
  have card : s.card ≤ (range (2*R+1)).card := by
    apply card_le_card_of_injOn (fun n => n/t-m/t)
    · intro n hn
      have u := (supp n hn).2.1
      have l := (supp m hm).2.2
      have width : n ≤ m + t*(2*R) := by
        apply Nat.le_of_mul_le_mul_left _ ha
        nlinarith only [u,l,show a*(m+t*(2*R)) = a*m + R*t*a + R*t*a by ring]
      have w : n/t ≤ (m + t*(2*R))/t := Nat.div_le_div_right width
      rw [Nat.add_mul_div_left _ _ ht] at w
      apply mem_range.mpr
      change n/t-m/t < 2*R+1
      omega
    · intro n hn k hk he
      have l : m/t ≤ n/t := Nat.div_le_div_right (min'_le _ _ hn)
      have r : m/t ≤ k/t := Nat.div_le_div_right (min'_le _ _ hk)
      change n/t-m/t = k/t-m/t at he
      have eq : n/t = k/t := by omega
      have d := Nat.mod_add_div n t
      rw [eq, mod n hn, ← mod k hk, Nat.mod_add_div] at d
      exact d.symm
  simpa using card

theorem noShared (p m s b a t k r : ℕ)
    (hmt : m.Coprime t) (hpm : p ∣ m) (hps : p ∣ s)
    (raw : b*m*k + t*b = a*r*s + t*a)
    (small : a < p ∧ b < p) : a = b := by
  have l : p ∣ b*m*k := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpm _) _
  have h : p ∣ a*r*s := dvd_mul_of_dvd_right hps _
  have e : t*a ≡ t*b [MOD p] := by
    unfold Nat.ModEq
    have w := congrArg (fun n => n % p) raw
    simpa only [Nat.add_mod (b*m*k), Nat.add_mod (a*r*s), Nat.mod_eq_zero_of_dvd l,
      Nat.mod_eq_zero_of_dvd h, zero_add, Nat.mod_mod] using w.symm
  have q : a % p = b % p := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.of_dvd_left hpm hmt) e
  rwa [Nat.mod_eq_of_lt small.1, Nat.mod_eq_of_lt small.2] at q

#print axioms fiber
#print axioms noShared
#print axioms bandUnit
#print axioms vanish
end Fiber41
