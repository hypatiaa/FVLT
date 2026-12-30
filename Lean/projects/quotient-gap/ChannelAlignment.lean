import Mathlib
namespace ChannelAlignment
open ArithmeticFunction Finset

def address (m : ℕ) := ∏ p ∈ m.primeFactors, p

theorem pairSign {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    moebius a * moebius b = liouville (a*b) := by
  rw [liouville_apply_mul, liouville_apply ha.ne_zero, liouville_apply hb.ne_zero,
      moebius_apply_of_squarefree ha, moebius_apply_of_squarefree hb]

theorem heightSign {a b g : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (eq : a*b = address (a*b)*g) :
    moebius a * moebius b = liouville (address (a*b)) * liouville g := by
  rw [pairSign ha hb, ← liouville_apply_mul, ← eq]

theorem rigid {x m n : ℕ} (hm : Squarefree m) (lo : 3*x < 2*m)
    (hi : n ≤ 2*x) (pos : 0 < n) (same : address m = address n) : m = n := by
  have h : m ∣ n := by
    have e : address m = m := Nat.prod_primeFactors_of_squarefree hm
    rw [← e, same]
    exact Nat.prod_primeFactors_dvd _
  obtain ⟨k,hk⟩ := h
  rcases k with _|_|k
  · simp [hk] at pos
  · simpa using hk.symm
  · nlinarith

theorem sameSign {x a b c d : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hc : Squarefree c) (hd : Squarefree d) (co : Nat.Coprime a b)
    (lo : 3*x < 2*(a*b)) (hi : c*d ≤ 2*x)
    (same : address (a*b) = address (c*d)) :
    moebius a * moebius b = moebius c * moebius d := by
  have sq := (Nat.squarefree_mul co).mpr ⟨ha,hb⟩
  have h := rigid sq lo hi (Nat.mul_pos (Nat.pos_of_ne_zero hc.ne_zero)
    (Nat.pos_of_ne_zero hd.ne_zero)) same
  rw [pairSign ha hb, pairSign hc hd,h]

theorem forcedCost {ι : Type} (rows : Finset ι) (w : ι → ℤ) (s : ℤ)
    (unit : |s| = 1) (equal : ∀ i ∈ rows, w i = s) :
    |∑ i ∈ rows, w i| = (rows.card : ℤ) := by
  rw [sum_congr rfl equal, sum_const, nsmul_eq_mul,abs_mul,unit,mul_one]
  simp

theorem needCredit (a b t budget : ℤ) :
    |a-b+t| ≤ budget ↔
    (|a|+|b|-|a-b|) + (|a-b|+|t|-|a-b+t|) ≥ |a|+|b|+|t|-budget := by omega

theorem witness :
    [3355,5005,3965,4697].Nodup ∧
    3355*5005 = 305305*55 ∧ 3965*4697 = 305305*61 ∧
    Nat.gcd 3355 5005 = 55 ∧ Nat.gcd 3965 4697 = 61 ∧
    30000000 < 2*(3355*5005) ∧ 3965*4697 ≤ 20000000 ∧
    (-1:ℤ)^3*(-1)^4 + (-1)^3*(-1)^3 = 0 := by decide +kernel
#print axioms pairSign
#print axioms heightSign
#print axioms rigid
#print axioms sameSign
#print axioms forcedCost
#print axioms needCredit
#print axioms witness
theorem prefixTest (s : Finset ℕ) (a b t : ℕ → ℤ) (owners : ℤ) :
    (∑ i ∈ s, (|a i-b i+t i|+2)/3) ≤ owners ↔
    (∑ i ∈ s, ((|a i|+|b i|-|a i-b i|) +
      (|a i-b i|+|t i|-|a i-b i+t i|))) ≥
    (∑ i ∈ s, (|a i|+|b i|+|t i| + (-|a i-b i+t i|)%3)) - 3*owners := by
  have h (i : ℕ) : |a i|+|b i|+|t i| + (-|a i-b i+t i|)%3 =
      ((|a i|+|b i|-|a i-b i|) + (|a i-b i|+|t i|-|a i-b i+t i|)) +
      3*((|a i-b i+t i|+2)/3) := by omega
  simp_rw [h]
  conv_rhs => rhs; lhs; rw [sum_add_distrib, ← mul_sum]
  omega

theorem sieveLower (n badSquares badShared good : ℕ)
    (cover : n*n ≤ good + 2*badSquares + badShared)
    (sq : 4*badSquares ≤ n*n + 4*n*Nat.sqrt (138*n))
    (sh : 4*badShared ≤ n*n + 12*n*Nat.sqrt (138*n) + 552*n)
    (large : 1000000 ≤ n) : n*n ≤ 8*good := by
  have h : 80*Nat.sqrt (138*n) ≤ n := by
    nlinarith [Nat.sqrt_le (138*n)]
  nlinarith [Nat.mul_le_mul_left n h]
#print axioms prefixTest
#print axioms sieveLower
end ChannelAlignment
