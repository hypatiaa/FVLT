import Dilation46
open PrimePairSwap Boundary45 Dilation46 Finset
namespace Witness46
lemma one {a b p : ℕ} (hp : Nat.Prime p) (hc : chi.val p = -1)
    (ho : ok p) (hm : p ∈ Ioc a b)
    (only : ∀ r ∈ Ioc a b, r ≠ p → ¬ ok r) :
    (∑ r ∈ Ioc a b, f r) = 1 := by
  rw [sum_eq_single_of_mem p hm]
  · have h : Nat.Coprime p 6 := ho.2.coprime_dvd_right (by decide)
    unfold f term
    rw [ite_eq_left ho,ite_eq_left h,ArithmeticFunction.moebius_apply_prime hp,hc]
    norm_num
  · intro i hi hne
    exact ite_eq_right (only i hi hne)

theorem reinforce : L 3553 = 1 ∧ H 3553 = 1 := by
  unfold L H
  have changeSign (m r : ℕ) (h : m = 91 ∨ m = 209) :
      (if ok r then term chi (m*r) else 0) = f r := by
    unfold f; split
    · exact Dilation46.sign (by assumption) h
    · rfl
  simp_rw [fun r => changeSign 91 r (.inl rfl),fun r => changeSign 209 r (.inr rfl)]
  constructor
  · apply one (p:=17) <;> decide +kernel
  · apply one (p:=23) <;> decide +kernel
#print axioms reinforce
end Witness46
