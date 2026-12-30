import Mathlib

namespace VernierFarey

theorem nested (m : ℤ) : (m-1)*(m+1) = m^2-1 := by ring

theorem farey (m : ℤ) :
    m*m - (m-1)*(m+1) = 1 ∧ (m-1)+m = 2*m-1 ∧ m+(m+1) = 2*m+1 := by
  constructor
  · rw [nested]; ring
  constructor <;> ring

theorem denominators (k : ℤ) :
    3*k*(6*k-1) - (3*k-1)*(6*k+1) = 1 ∧
    (3*k-1)+3*k = 6*k-1 ∧ (6*k-1)+(6*k+1) = 12*k := by
  constructor
  · ring
  constructor <;> ring

theorem dilation (a b u v g : ℤ) : g ∣ v*(g*a)-u*(g*b) := by
  exact ⟨v*a-u*b,by ring⟩

theorem opposite3 (k g : ℤ) :
    (g*(6*k-1) + g*(6*k+1)) % 3 = 0 := by
  rw [show g*(6*k-1) + g*(6*k+1) = 12*(g*k) by ring]
  omega

theorem opposite4 (k g : ℤ) :
    (g*(6*k-1) + g*(6*k+1)) % 4 = 0 := by
  rw [show g*(6*k-1) + g*(6*k+1) = 12*(g*k) by ring]
  omega

theorem invariant (u v a b : ℤ) (h : u = -v) (ha : a = -b) : u*a = v*b := by
  rw [h,ha]; ring

theorem left_only (k t : ℤ) (h : 150*t+23 = 6*k+1) : False := by omega

theorem blocked (k t : ℤ) (h : 150*t+23 = 6*k-1) : 25 ∣ 6*k+1 := by
  exact ⟨6*t+1,by omega⟩

theorem gap (g k : ℕ) (hk : 0 < k) :
    g*(6*k+1) - g*(6*k-1) = 2*g := by
  rw [← Nat.mul_sub, show 6*k+1-(6*k-1) = 2 by omega, Nat.mul_comm]

theorem charge (m G U L : ℕ) (h : 2*G*(m-U) ≤ 2*L) :
    G*m ≤ L+G*U := by
  by_cases hc : U ≤ m
  · rw [Nat.mul_sub] at h
    nlinarith [Nat.sub_add_cancel (Nat.mul_le_mul_left (2*G) hc)]
  · nlinarith [Nat.mul_le_mul_left G (le_of_not_ge hc)]

theorem sieveStep (j : ℚ) :
    (j-1)^2 = j*(j-2)+1 := by ring

theorem row (u v a b : ℤ) (h : u = -v) :
    u*a+v*b = u*(a-b) := by rw [h]; ring

theorem telescope (R : ℕ → ℤ) (a l : ℕ) :
    (∑ t ∈ Finset.range l, (R (a+t)-R (a+t+1))) = R a-R (a+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,ih,← Nat.add_assoc]
    ring

theorem signed_cost (I : Finset ℕ) (f r : ℕ → ℤ) (B D : ℤ)
    (hb : 0 ≤ B) (hf : ∀ i ∈ I, |f i| ≤ B)
    (hr : ∑ i ∈ I, |r i| ≤ 2*D) :
    |∑ i ∈ I, f i*r i| ≤ 2*B*D := by
  calc
    _ ≤ ∑ i ∈ I, |f i*r i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I, B*|r i| := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hf i hi) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hr hb]

theorem primitive (a b : ℕ) (h : Nat.Coprime a b) :
    ∃ u v : ℤ, (a:ℤ)*v - (b:ℤ)*u = 1 := by
  refine ⟨-Nat.gcdB a b, Nat.gcdA a b, ?_⟩
  have he := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one] at he
  push_cast at he
  linear_combination -he

theorem address (a b u v : ℤ) (h : a*v-b*u = 1) :
    a*(u+v) - (a+b)*u = 1 ∧ (a+b)*v - b*(u+v) = 1 := by
  constructor <;> linear_combination h

theorem strip (a b g : ℤ) :
    g^2*((a+b)^2-(b-a)^2) = 4*(g*a)*(g*b) := by ring

theorem partner (a b c d : ℕ) (hs : a+b = c+d) (he : a = d) : b = c := by omega

end VernierFarey

#print axioms VernierFarey.primitive
#print axioms VernierFarey.address
#print axioms VernierFarey.strip
#print axioms VernierFarey.partner
#print axioms VernierFarey.nested
#print axioms VernierFarey.farey
#print axioms VernierFarey.denominators
#print axioms VernierFarey.dilation
#print axioms VernierFarey.opposite3
#print axioms VernierFarey.opposite4
#print axioms VernierFarey.invariant
#print axioms VernierFarey.left_only
#print axioms VernierFarey.blocked
#print axioms VernierFarey.gap
#print axioms VernierFarey.charge
#print axioms VernierFarey.sieveStep
#print axioms VernierFarey.row
#print axioms VernierFarey.telescope
#print axioms VernierFarey.signed_cost
