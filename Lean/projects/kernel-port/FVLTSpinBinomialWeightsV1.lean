import FVLTSpinProductWeightsV1
import Mathlib.Data.Nat.Choose.Basic

/-! Closed forms for the actual cumulative weights. No tensor-space identification
or square-root conjugation is asserted by these arithmetic identities. -/
namespace FVLT.SpinBinomialWeightsV1
open SpinProductWeightsV1 IntegralSpinStringV1

theorem product_desc_factorial (a k : ℕ) :
    productWeight a k=k.factorial*a.descFactorial k := by
  induction k with
  | zero => simp [product_zero]
  | succ k ih =>
    rw [product_succ,ih,Nat.factorial_succ,Nat.descFactorial_succ]
    unfold edge
    ring

theorem product_binomial (a k : ℕ) :
    productWeight a k=k.factorial^2*a.choose k := by
  rw [product_desc_factorial,Nat.descFactorial_eq_factorial_mul_choose]
  ring

theorem product_factorial_quotient {a k : ℕ} (h : k≤a) :
    productWeight a k=k.factorial*(a.factorial/(a-k).factorial) := by
  rw [product_desc_factorial,Nat.descFactorial_eq_div h]

theorem normalized_product (a k : ℕ) :
    productWeight a k/(k.factorial^2)=a.choose k := by
  rw [product_binomial]
  simp [Nat.factorial_ne_zero]

theorem product_top (a : ℕ) : productWeight a a=a.factorial^2 := by
  rw [product_binomial,Nat.choose_self,mul_one]

theorem product_above {a k : ℕ} (h : a<k) : productWeight a k=0 := by
  rw [product_binomial,Nat.choose_eq_zero_of_lt h,mul_zero]

theorem product_pos_iff (a k : ℕ) : 0<productWeight a k ↔ k≤a := by
  constructor
  · intro h
    by_contra hn
    have hz := product_above (Nat.lt_of_not_ge hn)
    omega
  · exact product_pos

theorem form_binomial (a : ℕ) (x y : State a) :
    weightedForm a x y=
      ∑ k : Fin (a+1), ((k.val.factorial:ℤ)^2*(a.choose k.val:ℤ))*x k*y k := by
  unfold weightedForm
  apply Finset.sum_congr rfl
  intro k _
  rw [product_binomial]
  push_cast
  rfl

end FVLT.SpinBinomialWeightsV1
