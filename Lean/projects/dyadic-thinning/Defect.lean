import Adaptive
open Finset
namespace WindCap.Defect
variable {I : Type} [Fintype I]
open scoped Classical in
theorem noLeak (c : I → ℚ) :
    (∀ r : I → ℚ, (∑ i, r i) = 0 → (∑ i, c i*r i) = 0) ↔ ∀ i j, c i = c j := by
  constructor
  · intro h i j
    have a := h (fun k => (if i=k then 1 else 0) - (if j=k then 1 else 0))
      (by simp [sum_sub_distrib])
    simpa [mul_sub,sum_sub_distrib,mul_ite,sub_eq_zero] using a
  · intro hc r hr
    by_cases h : Nonempty I
    · obtain ⟨i⟩ := h
      simp_rw [show ∀ j, c j = c i from fun j => hc j i,← mul_sum,hr,mul_zero]
    · letI : IsEmpty I := not_nonempty_iff.mp h
      simp

theorem signedPair (c r : I → ℚ) (m : ℚ) :
    ∑ i, c i*r i = m * ∑ i, r i + ∑ i, (c i-m)*r i := by
  simp [sub_mul,sum_sub_distrib,mul_sum]

theorem path (a b x : ℚ) :
    (a-1)*x+(b-1)*(a*x) = (b-1)*x+(a-1)*(b*x) := by ring
theorem reinforce : (2-1 : ℚ)*1+(2-1)*(2*1) = 3 := by norm_num
#print axioms noLeak
#print axioms signedPair
#print axioms path
#print axioms reinforce
end WindCap.Defect
