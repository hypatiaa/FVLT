import OneProduct
open Finset
namespace Retain
theorem grouped (k : ℕ) (f b : ℕ → ℝ) (U : ℕ)
    (inv : (∑ m ∈ k.divisors, f (k/m)*b m) =
      f k - (if k ≤ U then f k else 0)) :
    (∑ m ∈ k.divisors, (-f (k/m))*b m) =
      if k ≤ U then 0 else -f k := by
  simp only [neg_mul, sum_neg_distrib, inv]
  split <;> ring

theorem primeStep (p k m M : ℕ) (hp : Nat.Prime p) (hk : 0 < k)
    (hs : k < M) (hl : 2*M < p) (hm : m ∣ p*k) :
    (M < p*k/m ↔ m ∣ k) := by
  have pm := hp.pos
  have hpos := Nat.pos_of_dvd_of_pos hm (Nat.mul_pos pm hk)
  constructor
  · intro h
    have hmul : p*k/m*m = p*k := Nat.div_mul_cancel hm
    have hd : p ∣ p*k/m*m := by rw [hmul]; exact dvd_mul_right p k
    rcases hp.dvd_or_dvd hd with ha | hb
    · obtain ⟨a,ha⟩ := ha
      rw [ha, Nat.mul_assoc] at hmul
      have eq := Nat.eq_of_mul_eq_mul_left pm hmul
      exact ⟨a, by rw [← eq, Nat.mul_comm]⟩
    · obtain ⟨b,hb⟩ := hb
      have hle : p ≤ m := Nat.le_of_dvd hpos ⟨b,hb⟩
      have lo : p*k/m*p ≤ p*k := by
        exact (Nat.mul_le_mul_left _ hle).trans hmul.le
      have lo2 := lo.trans (Nat.mul_comm p k).le
      have := Nat.le_of_mul_le_mul_right lo2 pm
      omega
  · intro h
    have eq : p*k/m = p*(k/m) := (Nat.mul_div_assoc p h)
    have pos : 0 < k/m := Nat.div_pos (Nat.le_of_dvd hk h) hpos
    have := Nat.mul_le_mul_left p pos
    rw [eq]
    omega

theorem affine (s : Finset ℕ) (c v : ℕ → ℝ) (a : ℝ)
    (hc : ∑ i ∈ s, c i = 1) (hv : ∀ i ∈ s, v i = a) :
    ∑ i ∈ s, c i * v i = a := by
  calc
    _ = ∑ i ∈ s, c i * a := sum_congr rfl fun i hi => by rw [hv i hi]
    _ = a := by rw [← sum_mul, hc, one_mul]
end Retain
#print axioms Retain.grouped
#print axioms Retain.primeStep
#print axioms Retain.affine
