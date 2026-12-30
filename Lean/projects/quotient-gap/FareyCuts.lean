import Mathlib

namespace FareyCuts

theorem even_address (a b : ℤ) (ha : a%2 = 1) (hb : b%2 = 1) :
    2 ∣ a+b := by omega

theorem obstruction (t q u r : ℤ) (hq : 2 ∣ q) (hr : 2 ∣ r) :
    t*r-u*q ≠ 1 ∧ t*r-u*q ≠ -1 := by
  have h := dvd_sub (dvd_mul_of_dvd_right hr t) (dvd_mul_of_dvd_right hq u)
  omega

theorem below_order (n H a b : ℕ) (hl : n < a) (hr : n < b)
    (hH : H < 2*n) : H < a+b := by omega

theorem split (P U r : ℤ) : (P-U)*r+U*r=P*r := by ring

theorem extremes (P U B T : ℤ) (lo : 0 ≤ U) (hi : U ≤ T)
    (hc : |P-U| ≤ B) : -B ≤ P ∧ P ≤ T+B := by
  rw [abs_le] at hc
  omega

theorem drawdown (Pi Pj Ui Uj B : ℤ) (hm : Ui ≤ Uj)
    (hi : |Pi-Ui| ≤ B) (hj : |Pj-Uj| ≤ B) : Pi-Pj ≤ 2*B := by
  rw [abs_le] at hi hj
  omega

-- M is the running maximum of P, including the empty prefix.
-- A counts positive entries still to come.
def reserve (M A T B : ℤ) := max 0 (max (M-B) (T-A))

theorem start (A T B : ℤ) (ha : T ≤ A) (hb : 0 ≤ B) :
    reserve 0 A T B = 0 := by unfold reserve; omega

theorem finish (M T B : ℤ) (ht : 0 ≤ T) (hm : M ≤ T+B) :
    reserve M 0 T B = T := by unfold reserve; omega

theorem plus (M P A T B : ℤ) (hm : P ≤ M) :
    let d := reserve (max M (P+1)) (A-1) T B - reserve M A T B
    d = 0 ∨ d = 1 := by
  dsimp [reserve]
  omega

theorem minus (M P A T B : ℤ) (hm : P ≤ M) :
    reserve (max M (P-1)) A T B = reserve M A T B := by
  unfold reserve
  omega

theorem achieved (M P A T B : ℤ) (hl : -B ≤ P)
    (hm : P ≤ M) (hd : M-P ≤ 2*B) (ha : T-A ≤ P) :
    |P-reserve M A T B| ≤ B := by
  rw [abs_le]
  unfold reserve
  omega

theorem optimal (M P A T B U V : ℤ) (hm : P ≤ M)
    (ha : T-A ≤ P) (hu : 0 ≤ U) (hv : V ≤ U)
    (hp : |P-U| ≤ B) (hpeak : |M-V| ≤ B) :
    |P-reserve M A T B| ≤ B := by
  have h := extremes P U B U hu le_rfl hp
  exact achieved M P A T B h.1 hm (drawdown M P V U B hv hpeak hp) ha

theorem abel (P R : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (P (j+1)-P j)*R j) =
    P n*R n - P 0*R 0 + ∑ j ∈ Finset.range n, P (j+1)*(R j-R (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

theorem joint (P U R : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (P (j+1)-U (j+1))*(R j-R (j+1))) +
    (∑ j ∈ Finset.range n, U (j+1)*(R j-R (j+1))) =
    ∑ j ∈ Finset.range n, P (j+1)*(R j-R (j+1)) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => split _ _ _

theorem quadratic (T : ℤ) (R : ℕ → ℤ) (n : ℕ) (h : R n = T) :
    T*R n = T^2 := by rw [h]; ring

theorem combined (P U R : ℕ → ℤ) (n : ℕ) (h0 : P 0 = 0) (hr : R n = P n) :
    (∑ j ∈ Finset.range n, (P (j+1)-P j)*R j) =
    (P n)^2 + (∑ j ∈ Finset.range n, (P (j+1)-U (j+1))*(R j-R (j+1))) +
    ∑ j ∈ Finset.range n, U (j+1)*(R j-R (j+1)) := by
  rw [abel, add_assoc ((P n)^2), joint, quadratic (P n) R n hr, h0, zero_mul, sub_zero]

theorem shared_parent (a g b c : ℕ) :
    ¬ Disjoint ({g*a,g*b} : Finset ℕ) ({g*a,g*c} : Finset ℕ) := by
  intro h
  exact Finset.disjoint_left.mp h (show g*a ∈ ({g*a,g*b} : Finset ℕ) by simp) (by simp)

theorem low (n a b : ℕ) (hn : 0 < n) (ha : 5*n ≤ 4*a) (hb : 5*n ≤ 4*b)
    (ua : 4*a ≤ 5*n+n/5) (ub : 4*b ≤ 5*n+n/5) :
    3*n^2 < 2*a*b ∧ 2*a*b ≤ 4*n^2 := by
  have hx : 10*a ≤ 13*n := by omega
  have hy : 10*b ≤ 13*n := by omega
  constructor
  · nlinarith [Nat.mul_le_mul ha hb,Nat.mul_pos hn hn]
  · nlinarith [Nat.mul_le_mul hx hy]

theorem high (n a b : ℕ) (hn : 0 < n) (ha : 5*n ≤ 4*a) (hb : 33*n ≤ 20*b) :
    4*n^2 < 2*a*b := by
  nlinarith [Nat.mul_le_mul ha hb,Nat.mul_pos hn hn]

theorem control (m D t cross rest : ℤ) (hc : |cross| ≤ 2*m)
    (hr : |rest| ≤ D-2*m) :
    m^2-2*D ≤ t^2 + m^2 + 2*cross + rest := by
  rw [abs_le] at hc hr
  nlinarith [sq_nonneg t]

end FareyCuts

#print axioms FareyCuts.low
#print axioms FareyCuts.high
#print axioms FareyCuts.control

#print axioms FareyCuts.combined
#print axioms FareyCuts.shared_parent
#print axioms FareyCuts.even_address
#print axioms FareyCuts.obstruction
#print axioms FareyCuts.below_order
#print axioms FareyCuts.split
#print axioms FareyCuts.extremes
#print axioms FareyCuts.drawdown
#print axioms FareyCuts.start
#print axioms FareyCuts.finish
#print axioms FareyCuts.plus
#print axioms FareyCuts.minus
#print axioms FareyCuts.achieved
#print axioms FareyCuts.optimal
#print axioms FareyCuts.abel
#print axioms FareyCuts.joint
#print axioms FareyCuts.quadratic
