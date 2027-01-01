import Mathlib
namespace ShiftPen

theorem inside (y H a d x : ℝ) (h : 0 ≤ H) (ha : 0 ≤ a) (hd : a ≤ d)
    (l : y+a*H < x) (r : x ≤ y+a*H+(1-d)*H) :
    y < x ∧ x ≤ y+H := by
  constructor <;> nlinarith

theorem child (q x y H a d : ℝ) (hq : 0 < q) :
    (y+a*H < q*x ∧ q*x ≤ y+a*H+(1-d)*H) ↔
    ((y+a*H)/q < x ∧ x ≤ (y+a*H+(1-d)*H)/q) := by
  rw [div_lt_iff₀ hq, le_div_iff₀ hq, mul_comm x q]

theorem edges (u v : ℝ) (a : u^2 ≤ 1/10000) (b : v^2 ≤ 1/10000) :
    u+v ≤ 2/100 := by
  nlinarith [sq_nonneg (u-1/100), sq_nonneg (v-1/100)]

theorem first (s g : ℝ) (h : 94/100 ≤ s) (k : s^2 ≤ g + (104/100)^2*(134/1000)) :
    7/100 < 3*g^2-2*s^4 := by
  have t : 835/1000*s^2 ≤ g := by nlinarith [sq_nonneg (s-94/100)]
  have u : (835/1000*s^2)^2 ≤ g^2 := by gcongr
  have v : (94/100:ℝ)^4 ≤ s^4 := by gcongr
  nlinarith

theorem later (s p z : ℝ) (a : 94/100 ≤ s) (b : p ≤ 1/18) (c : z ≤ p*s^2) :
    45/100 < s^4-6*z+3*p^2 := by
  have t : (94/100:ℝ)^2 ≤ s^2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg s), sq_nonneg (s^2-94^2/100^2), sq_nonneg p]

theorem cutoff (H : ℝ) (k : ℕ) (h : 1 ≤ H) (p : (2*H)^3 ≤ 2^k) :
    2 / (2:ℝ)^k ≤ 1/(4*H^3) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem telescope (a b c d A B C D : ℝ) :
    a*b*c*d-A*B*C*D =
    (a-A)*b*c*d + A*(b-B)*c*d + A*B*(c-C)*d + A*B*C*(d-D) := by ring

theorem error (H e : ℝ) (h : 1 ≤ H) (p : e ≤ 1/(4*H^3)) :
    (2*H)^4 * (2^4 * 4 * 2^3 * e) ≤ 2048*H := by
  have t := (le_div_iff₀ (by positivity : 0 < 4*H^3)).mp p
  nlinarith [mul_le_mul_of_nonneg_right t (show 0 ≤ H by linarith)]

end ShiftPen
#print axioms ShiftPen.inside
#print axioms ShiftPen.child
#print axioms ShiftPen.edges
#print axioms ShiftPen.first
#print axioms ShiftPen.later
#print axioms ShiftPen.cutoff
#print axioms ShiftPen.telescope
#print axioms ShiftPen.error
