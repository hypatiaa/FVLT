import Mathlib
namespace LabelSix
noncomputable def moment (u : ℂ) (k : ℕ) : ℂ :=
  (4*2^k+3*(1+u)^k+(-1+u)^k+(-1-u)^k+3*(1-u)^k)/12

theorem projector (u : ℂ) (h : u^2 = -3) :
    moment u 0 = 1 ∧ moment u 1 = 1 ∧ moment u 2 = 0 ∧
    moment u 3 = 0 ∧ moment u 4 = 0 := by
  unfold moment
  refine ⟨by norm_num, by ring, ?_, ?_, ?_⟩
  · linear_combination (2/3:ℂ)*h
  · linear_combination h
  · linear_combination ((2*u^2+6)/3)*h

theorem fifthAlias (u : ℂ) (h : u^5 = 1) :
    (2*u)^4 * u / 2 = 8 := by
  linear_combination 8*h

theorem coincide (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2+b^2 ≤ (a+b)^2 := by nlinarith

theorem repeatCost (a b c : ℝ) :
    (a+b+c)^2 = a^2+b^2+c^2 + 2*(a*b+b*c+c*a) := by ring

theorem distinctPower (T P U D : ℂ) :
    T*(T^3-3*T*P+2*U)-3*(P*(T^2-P)-2*T*U+2*D) =
    T^4-6*P*T^2+3*P^2+8*T*U-6*D := by ring

theorem perturb : (3:ℝ)*(2/1000)*(21/10)*(1+134/1000)*(5/2) +
    2*4*(2/1000)*(105/100)^3 < 6/100 := by norm_num

theorem first (s g : ℝ) (h : 96/100 ≤ s) (k : s^2 ≤ g + (104/100)^2*(134/1000)) :
    9/100 < 3*g^2-2*s^4 := by
  have t : 84/100*s^2 ≤ g := by nlinarith [sq_nonneg (s-96/100)]
  have u : (84/100*s^2)^2 ≤ g^2 := by gcongr
  have v : (96/100:ℝ)^4 ≤ s^4 := by gcongr
  nlinarith

theorem later (s p z : ℝ) (a : 96/100 ≤ s) (b : p ≤ 1/18) (c : z ≤ p*s^2) :
    1/2 < s^4-6*z+3*p^2 := by
  have t : (96/100:ℝ)^2 ≤ s^2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg s), sq_nonneg (s^2-96^2/100^2), sq_nonneg p]

theorem step (h x d t : ℝ) (u : t ≤ 1)
    (a : h*(1+t) ≤ 2*t*x) (b : h ≤ 2*d) :
    h-d ≤ t*(x-d) := by nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr u)]

theorem stages : (2:ℝ)/3 ≤ 2^15/(9999+2^15) := by norm_num
end LabelSix

#print axioms LabelSix.projector
#print axioms LabelSix.fifthAlias
#print axioms LabelSix.coincide
#print axioms LabelSix.repeatCost
#print axioms LabelSix.distinctPower
#print axioms LabelSix.perturb
#print axioms LabelSix.first
#print axioms LabelSix.later
#print axioms LabelSix.step
#print axioms LabelSix.stages
