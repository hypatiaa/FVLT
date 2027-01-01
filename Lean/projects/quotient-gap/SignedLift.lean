import GramLift
open Finset Matrix GramLift ArithmeticFunction
namespace SignedLift
noncomputable section
variable {n : ℕ}
theorem divisorSum (a d : Idx n) :
    (∑ b : Idx n, if d.val ∣ b.val then H n a b else 0) =
      ∑ x : Idx n, R n x a * K n x d := by
  have eq : B n * Z n = (R n)ᵀ * K n := by
    unfold B
    rw [Matrix.mul_assoc,GramLift.reverse, Matrix.mul_one]
  have h := congrArg (fun A : Matrix (Idx n) (Idx n) ℝ => A a d) eq
  simpa only [Matrix.mul_apply,entry,Z,mul_ite,mul_one,mul_zero,transpose_apply] using h

theorem low (a d : Idx n) (hd : d.val ≤ n) :
    (∑ b : Idx n, if d.val ∣ b.val then H n a b else 0) = 0 := by
  rw [divisorSum]
  simp [K,not_lt.mpr hd]

theorem erase (hn : 1 ≤ n) (a : Idx n) :
    ∑ b : Idx n, H n a b = 0 := by
  let e : Idx n := ⟨1,oneSite hn⟩
  have eq : B n * Z n = (R n)ᵀ * K n := by
    unfold B
    rw [Matrix.mul_assoc,GramLift.reverse, Matrix.mul_one]
  have h := congrArg (fun A : Matrix (Idx n) (Idx n) ℝ => A a e) eq
  have z (b : Idx n) : Z n b e = 1 := by simp [Z,e]
  have k (b : Idx n) : K n b e = 0 := by simp [K,e,not_lt.mpr hn]
  simpa only [Matrix.mul_apply,entry,z,k,mul_one,mul_zero,sum_const_zero] using h

theorem recover (hn : 1 ≤ n) (e : Idx n) (he : e.val = 1) :
    (∑ b ∈ univ.erase e, H n 1 b) = -H n 1 1 := by
  have h := erase hn e
  rw [← add_sum_erase _ _ (mem_univ e),he] at h
  linarith

def Matches (c : Idx n → ℝ) := ∀ p : Idx n, n < p.val →
  (∑ a, R n p a * c a) = f p.val

theorem primeRow (e p : Idx n) (he : e.val = 1) (hp : p.val.Prime)
    (hb : n < p.val) (c : Idx n → ℝ) (hc : Matches c) :
    c p = c e - 1 := by
  have ne : p ≠ e := by rintro rfl; exact hp.ne_one he
  have hf : f p.val = -1 := by
    simp [f,(mem_filter.mp p.property).2,moebius_apply_prime hp]
  have eq := hc p hb
  rw [hf,← add_sum_erase _ _ (mem_univ e),
    sum_eq_single_of_mem p (mem_erase.mpr ⟨ne,mem_univ _⟩)] at eq
  · have re : R n p e = -1 := by simp [R,R0,he,hf]
    have rp : R n p p = 1 := by simp [R,R0,Nat.div_self hp.pos,f]
    rw [re,rp] at eq
    linarith
  · intro x hx hxp
    have h : ¬ x.val ∣ p.val := by
      intro hd
      rcases (Nat.dvd_prime hp).mp hd with u|u
      · exact (mem_erase.mp hx).1 (Subtype.ext (u.trans he.symm))
      · exact hxp (Subtype.ext u)
    simp [R,R0,h]

theorem cost (e : Idx n) (he : e.val = 1) (c : Idx n → ℝ) (hc : Matches c)
    (P : Finset (Idx n)) (hp : ∀ p ∈ P, p.val.Prime ∧ n < p.val) :
    (P.card:ℝ) * (c e - 1)^2 + (c e)^2 ≤ ∑ a, (c a)^2 := by
  have h : e ∉ P := fun h => (hp e h).1.ne_one he
  have eq : ∑ p ∈ P, (c p)^2 = (P.card:ℝ) * (c e - 1)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun p h => by rw [primeRow e p he (hp p h).1 (hp p h).2 c hc]
  rw [← eq,add_comm]
  have hh := sum_insert (f := fun a => (c a)^2) h
  rw [← hh]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem floorCost (e : Idx n) (he : e.val = 1) (c : Idx n → ℝ) (hc : Matches c)
    (P : Finset (Idx n)) (hp : ∀ p ∈ P, p.val.Prime ∧ n < p.val) :
    (P.card:ℝ) / (P.card+1:ℝ) ≤ ∑ a, (c a)^2 := by
  refine le_trans ?_ (cost e he c hc P hp)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (((P.card:ℝ)+1)*c e - P.card)]
end
#print axioms divisorSum
#print axioms low
#print axioms erase
#print axioms recover
#print axioms primeRow
#print axioms cost
#print axioms floorCost
end SignedLift
