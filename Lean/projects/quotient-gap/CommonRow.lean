import OneProduct
namespace CommonRow

theorem split (A P W : ℝ) (h : 0 < A) :
    W = P^2/A + (W - 2*(P/A)*P + (P/A)^2*A) := by
  field_simp
  ring

theorem necessary (A P W E : ℝ) (h : 0 < A) (hw : |W| ≤ E)
    (hp : 2*E ≤ P^2/A) :
    W - 2*(P/A)*P + (P/A)^2*A ≤ -(P^2/A)/2 := by
  have t := split A P W h
  have u := (le_abs_self W).trans hw
  linarith

theorem correction (C F G : ℝ) :
    (F + 2*C + G) - 2*(C + G) + G = F := by ring

theorem fourth (a b c : ℝ) (ha : a ≤ 977/1000) (hb : b ≤ 5/1000)
    (hc : c ≤ 11/10000) : a+b+c < 99/100 := by linarith

theorem integerRatio :
    (955792961526892132115646367744 : ℚ) / 175921860444160000000000000000
    / (15358/10000)^4 < 977/1000 := by norm_num

theorem weightRoom : (99/100 : ℚ)^256 * 9 < 1 := by norm_num

theorem absorb (X E k : ℝ) (hk : k < 1) (h : X ≤ E + k*X) :
    X ≤ E/(1-k) := by
  apply (le_div_iff₀ (by linarith : 0 < 1-k)).2
  linarith
end CommonRow
#print axioms CommonRow.split
#print axioms CommonRow.necessary
#print axioms CommonRow.correction
#print axioms CommonRow.fourth
#print axioms CommonRow.integerRatio
#print axioms CommonRow.weightRoom
#print axioms CommonRow.absorb
