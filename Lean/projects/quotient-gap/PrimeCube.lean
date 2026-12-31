import ZoneCube
open Finset CutTwin
namespace PrimeCube

theorem cofactor (n p r : ℕ) (hp : 111*n < 700*p ∧ 700*p ≤ 139*n)
    (hl : n < r*p) (hu : 100*(r*p) ≤ 174*n) (hr : r%6=1 ∨ r%6=5) : r=7 := by
  have h1 : 5 < r := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  have h2 : r < 11 := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  omega

theorem alone (n p r : ℕ) (hp : n < p) (hl : n < r*p)
    (hu : 100*(r*p) ≤ 174*n) : r=1 := by
  have h2 : r < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  have h0 : r ≠ 0 := by
    intro hz
    simp [hz] at hl
  omega

def twist (P : Finset ℕ) (a : ℕ) : ℤ := ∏ p ∈ P, if p ∣ a then (-1 : ℤ) else 1

theorem mult (P : Finset ℕ) (a b : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : a.Coprime b) : twist P (a*b) = twist P a * twist P b := by
  unfold twist
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p i
  have he : ¬ (p ∣ a ∧ p ∣ b) := by
    intro hh
    have hd := Nat.dvd_gcd hh.1 hh.2
    rw [h.gcd_eq_one] at hd
    exact (hp p i).not_dvd_one hd
  simp only [(hp p i).dvd_mul]
  split_ifs <;> first | norm_num; done | tauto

theorem growth (P : Finset ℕ) (a b : ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (h : a.Coprime b) (hb : ∀ p ∈ P, b < p) (hb0 : 0 < b)
    (f : ℕ → ℤ) (hf : f (a*b) = - f a) :
    f (a*b)*twist P (a*b) = -(f a*twist P a) := by
  have ht : twist P b = 1 := by
    apply prod_eq_one
    intro p i
    exact ite_eq_right (fun hd => (hb p i).not_ge (Nat.le_of_dvd hb0 hd))
  rw [mult P a b hp h, ht, hf, mul_one, neg_mul]

theorem single (P : Finset ℕ) (a p : ℕ) (hi : p ∈ P) (hd : p ∣ a)
    (h : ∀ r ∈ P, r ≠ p → ¬ r ∣ a) : twist P a = -1 := by
  unfold twist
  rw [prod_eq_single_of_mem p hi (fun r j hr => ite_eq_right (h r j hr)), ite_eq_left hd]

theorem cross (n a b : ℕ) (ha : 1000*a ≤ 1158*n) (hb : 1000*b ≤ 1303*n)
    (h : 1000*a ≤ 1148*n ∨ 1000*b ≤ 1293*n) : K n a b = 1 := by
  unfold K
  rcases h with h|h
  · have := Nat.mul_le_mul h hb
    split <;> nlinarith
  · have := Nat.mul_le_mul ha h
    split <;> nlinarith

theorem peak (n a b : ℕ) (hn : 0 < n) (ha : 1156*n ≤ 1000*a)
    (hb : 1301*n ≤ 1000*b) (ha' : 1000*a ≤ 1158*n) (hb' : 1000*b ≤ 1303*n) :
    K n a b = 2 := by
  have := Nat.mul_le_mul ha hb
  have h := Nat.mul_le_mul ha' hb'
  unfold K
  rw [ite_eq_left (show 3*n*n < 2*a*b ∧ 2*a*b ≤ 4*n*n from ⟨by nlinarith [Nat.mul_pos hn hn], by nlinarith⟩)]

end PrimeCube

#print axioms PrimeCube.cofactor
#print axioms PrimeCube.alone
#print axioms PrimeCube.mult
#print axioms PrimeCube.growth
#print axioms PrimeCube.single
#print axioms PrimeCube.cross
#print axioms PrimeCube.peak
