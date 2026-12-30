import Mathlib

namespace ProfileInterference
open ArithmeticFunction Nat Finset

theorem withinProfile {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (h : cardFactors d = cardFactors e) :
    moebius d * moebius e = 1 := by
  have eq : moebius d = moebius e := by
    rw [moebius_apply_of_squarefree hd, moebius_apply_of_squarefree he, h]
  rw [eq, ← sq, moebius_sq_eq_one_of_squarefree he]

theorem sameGain {d e : ℕ} (hd : Squarefree d) (he : Squarefree e)
    (h : cardFactors d = cardFactors e) (b : ℤ) (hb : 0 ≤ b) :
    1 ≤ moebius d * moebius e * (1+b) := by
  rw [withinProfile hd he h]
  omega

-- The ordered kernel has weights one and two.
def kernel (n d e : ℤ) : ℤ :=
  if 3*n^2 < 2*d*e ∧ 2*d*e ≤ 4*n^2 then 2 else 1

theorem limits (n d e : ℤ) : 1 ≤ kernel n d e ∧ kernel n d e ≤ 2 := by
  unfold kernel
  split <;> decide

theorem corners (n a b c d : ℤ) (hn : 0 < n)
    (ha : 104*n < 100*a ∧ 100*a ≤ 108*n)
    (hb : 120*n < 100*b ∧ 100*b ≤ 122*n)
    (hc : 146*n < 100*c ∧ 100*c ≤ 150*n)
    (hd : 168*n < 100*d ∧ 100*d ≤ 172*n) :
    kernel n a c = 2 ∧ kernel n a d = 2 ∧ kernel n b c = 2 ∧ kernel n b d = 1 := by
  have lo : 3*n^2 < 2*a*c := by
    nlinarith [mul_lt_mul_of_pos_right ha.1 (show 0 < 100*c by omega),
      mul_lt_mul_of_pos_left hc.1 (show 0 < 104*n by omega)]
  have hi : 2*a*d ≤ 4*n^2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha.2 (show 0 ≤ 100*d by omega),
      mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ 108*n by omega)]
  have mid : 2*b*c ≤ 4*n^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hb.2 (show 0 ≤ 100*c by omega),
      mul_le_mul_of_nonneg_left hc.2 (show 0 ≤ 122*n by omega)]
  have out : 4*n^2 < 2*b*d := by
    nlinarith [mul_lt_mul_of_pos_right hb.1 (show 0 < 100*d by omega),
      mul_lt_mul_of_pos_left hd.1 (show 0 < 120*n by omega)]
  have ac : 2*a*c ≤ 2*a*d := by nlinarith [show c ≤ d by omega, show 0 ≤ a by omega]
  have bc : 2*a*c ≤ 2*b*c := by nlinarith [show a ≤ b by omega, show 0 ≤ c by omega]
  simp [kernel, lo, hi, mid, le_trans ac hi, lt_of_lt_of_le lo ac,
    lt_of_lt_of_le lo bc, not_le.mpr out]

-- Opposite signs in each half, with four blocks of equal size m.
theorem cross (x y m : ℤ) :
    2 * (2*(x*m)*(y*m) + 2*(x*m)*(-y*m) + 2*(-x*m)*(y*m) + (-x*m)*(-y*m))
      = -2*x*y*m^2 := by
  ring

def response (c l h m x y : ℤ) : ℤ := c + l*x + h*y - 2*x*y*m^2

theorem contrast (c l h m : ℤ) :
    response c l h m 1 1 - response c l h m 1 (-1) -
    response c l h m (-1) 1 + response c l h m (-1) (-1) = -8*m^2 := by
  unfold response
  ring

theorem floorBound (c l h m t : ℤ)
    (hpp : |response c l h m 1 1| ≤ t) (hpm : |response c l h m 1 (-1)| ≤ t)
    (hmp : |response c l h m (-1) 1| ≤ t) (hmm : |response c l h m (-1) (-1)| ≤ t) :
    2*m^2 ≤ t := by
  have eq := contrast c l h m
  rw [abs_le] at hpp hpm hmp hmm
  linarith

theorem minority (p r w : ℤ) (hr : 0 ≤ r) (hp : 12*p ≤ r)
    (hw : r^2 - 6*p*r ≤ w) : r^2 ≤ 2*w := by
  nlinarith [mul_le_mul_of_nonneg_right hp hr]

-- One row per owner. The constant square is included through the common row term.
theorem rowIdentity (s : Finset ℕ) (u band : ℕ → ℤ) :
    (∑ i ∈ s, u i)^2 + (∑ i ∈ s, u i * band i) =
    ∑ i ∈ s, u i * ((∑ j ∈ s, u j) + band i) := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sq]

theorem rowBudget (s : Finset ℕ) (u band : ℕ → ℤ) (C : ℤ)
    (h : ∑ i ∈ s, |u i * ((∑ j ∈ s, u j) + band i)| ≤ C) :
    |(∑ i ∈ s, u i)^2 + (∑ i ∈ s, u i * band i)| ≤ C := by
  rw [rowIdentity]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) h

-- P and N count the two signs. The oriented unlike count includes both orders.
theorem parityLower (p q same opp : ℤ) (hs : p^2 + q^2 ≤ same)
    (ho : opp ≤ 4*p*q) :
    (p+q)^2 - 6*p*(p+q) ≤ same-opp := by
  nlinarith [sq_nonneg p]

theorem imbalance (p q same opp : ℤ) (hr : 0 ≤ p+q)
    (hp : 12*p ≤ p+q) (hs : p^2 + q^2 ≤ same) (ho : opp ≤ 4*p*q) :
    (p+q)^2 ≤ 2*(same-opp) := by
  exact minority p (p+q) (same-opp) hr hp (parityLower p q same opp hs ho)

theorem fourFailure (c l h m n C : ℤ) (large : C*n < 2*m^2) :
    C*n < |response c l h m 1 1| ∨ C*n < |response c l h m 1 (-1)| ∨
    C*n < |response c l h m (-1) 1| ∨ C*n < |response c l h m (-1) (-1)| := by
  by_contra! hbad
  exact (not_le.mpr large) (floorBound c l h m (C*n) hbad.1 hbad.2.1 hbad.2.2.1 hbad.2.2.2)

-- A single finite partition of signed row charges.
theorem partitionRows (s keys : Finset ℕ) (key : ℕ → ℕ) (u : ℕ → ℤ)
    (covers : ∀ i ∈ s, key i ∈ keys) :
    (∑ k ∈ keys, ∑ i ∈ s, if key i = k then u i else 0) = ∑ i ∈ s, u i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => by simp [covers i hi]

-- An actual two-profile move. A squarefree k gives opposite nonzero signs.
theorem transfer (k : ℕ) (h : Nat.Coprime 95 k) (j : Nat.Coprime 101 k) :
    moebius (95*k) = moebius k ∧ moebius (101*k) = -moebius k := by
  have a : moebius 95 = 1 := by
    rw [show (95 : ℕ) = 5*19 by decide,
      IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius (show Nat.Coprime 5 19 by decide),
      moebius_apply_prime (show Nat.Prime 5 by decide),
      moebius_apply_prime (show Nat.Prime 19 by decide)]
    norm_num
  rw [IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius h,
      IsMultiplicative.map_mul_of_coprime isMultiplicative_moebius j,
      a, moebius_apply_prime (show Nat.Prime 101 by decide)]
  simp

theorem strip (k : ℕ) (h : Nat.Coprime 95 k) (j : Nat.Coprime 101 k) (a b : ℤ) :
    moebius (95*k)*a + moebius (101*k)*b = moebius k*(a-b) := by
  obtain ⟨u,v⟩ := transfer k h j
  rw [u,v]
  ring

theorem pairedBound (k : ℕ) (h : Nat.Coprime 95 k) (j : Nat.Coprime 101 k)
    (n d : ℤ) :
    |moebius (95*k)*kernel n d (95*k) + moebius (101*k)*kernel n d (101*k)| ≤ 1 := by
  rw [strip k h j, abs_mul]
  have a := limits n d (95*k)
  have b := limits n d (101*k)
  have hmu : |moebius k| ≤ 1 := abs_moebius_le_one
  have hd : |kernel n d (95*k) - kernel n d (101*k)| ≤ 1 := by
    rw [abs_le]
    omega
  exact (mul_le_mul_of_nonneg_right hmu (abs_nonneg _)).trans (by simpa using hd)

end ProfileInterference

#print axioms ProfileInterference.withinProfile
#print axioms ProfileInterference.sameGain
#print axioms ProfileInterference.limits
#print axioms ProfileInterference.corners
#print axioms ProfileInterference.cross
#print axioms ProfileInterference.contrast
#print axioms ProfileInterference.floorBound
#print axioms ProfileInterference.minority
#print axioms ProfileInterference.rowIdentity
#print axioms ProfileInterference.rowBudget
#print axioms ProfileInterference.parityLower
#print axioms ProfileInterference.imbalance
#print axioms ProfileInterference.fourFailure
#print axioms ProfileInterference.partitionRows
#print axioms ProfileInterference.transfer
#print axioms ProfileInterference.strip
#print axioms ProfileInterference.pairedBound
