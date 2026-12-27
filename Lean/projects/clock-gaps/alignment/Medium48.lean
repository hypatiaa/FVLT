import Factor48
open ArithmeticFunction
namespace Medium48
-- h means all remaining primes lie above the medium cutoff.
theorem prime_rest {n K : ℕ} (lo : 1 < n) (hi : n < K^2)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → K ≤ p) : n.Prime := by
  by_contra hn
  have b := h n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have c := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  nlinarith
def tail (K n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → K ≤ p
theorem zero_row {K a b : ℕ} (la : K ≤ a) (lb : K ≤ b) (hk : 1 < K)
    (ha : a < K^2) (hb : b < K^2) (u : tail K a) (v : tail K b) :
    moebius a * moebius b = 1 := by
  rw [moebius_apply_prime (prime_rest (hk.trans_le la) ha u),
      moebius_apply_prime (prime_rest (hk.trans_le lb) hb v)]
  decide
theorem one_row {K a b p : ℕ} (la : K ≤ p*a) (lb : K ≤ b) (hk : 1 < K)
    (ha : p*a < K^2) (hb : b < K^2) (u : tail K a) (v : tail K b)
    (hp : p.Prime) (hm : p < K) : moebius (p*a) * moebius b = -1 := by
  have a1 : 1 < a := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have lt : a < K^2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left a hp.pos) ha
  have cp := hp.coprime_iff_not_dvd.mpr (fun d => hm.not_ge (u p hp d))
  rw [Factor48.strip hp cp, moebius_apply_prime (prime_rest a1 lt u),
      moebius_apply_prime (prime_rest (hk.trans_le lb) hb v)]
  decide
theorem cross (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a - b)^2 = a^2 + b^2 - 2*a*b ∧
    ((a-b)^2 < a^2 ↔ 0 < b ∧ b < 2*a) := by
  constructor
  · ring
  · constructor
    · intro h
      constructor
      · by_contra! h0
        nlinarith
      · by_contra! h0
        nlinarith
    · rintro ⟨h,k⟩
      nlinarith
#print axioms zero_row
#print axioms one_row
#print axioms cross
end Medium48
