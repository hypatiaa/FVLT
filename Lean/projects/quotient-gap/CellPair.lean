import Mathlib
namespace CellPair

theorem clip (x z y H a b : ℝ) :
    (a ≤ y ∧ y < b ∧ y < x ∧ x ≤ y+H ∧ y < z ∧ z ≤ y+H) ↔
    max a (max x z-H) ≤ y ∧ y < min b (min x z) := by
  simp only [max_le_iff, lt_min_iff, sub_le_iff_le_add]
  aesop

theorem third (H p q r : ℝ) (h : 1 ≤ H) (a : 0 < p) (b : 0 < q) (c : 0 < r)
    (u : H^2 < p^5) (v : H^2 < q^5) (w : H^2 < r^5) : H < p*q*r := by
  by_contra! t
  have i : H^5 ≤ H^6 := by exact pow_le_pow_right₀ h (by decide)
  have j : (p*q*r)^5 ≤ H^5 := by gcongr
  have l : H^2*H^2*H^2 < p^5*q^5*r^5 := by gcongr
  nlinarith

theorem masks (k : ℕ) (h : k ≤ 2) (t : ℝ) :
    (1-(k:ℝ)+(k:ℝ)*((k:ℝ)-1)/2)*(1-t) =
    (if k = 0 then 1-t else 0) := by
  interval_cases k <;> norm_num

theorem expansion (s a c p u v : ℝ) :
    s^2-a+c-p+u-v = (s^2-p)-(a-u)+(c-v) := by ring

theorem variance (a b : ℝ) :
    (a^2-b^2)^2 = (a-b)^2*(a+b)^2 := by ring

theorem project (s g : ℝ) (h : 0 ≤ s) (v : 1-s^2 ≤ 8/128)
    (p : 999/1000*s ≤ g) : 965/1000 < g := by
  nlinarith

theorem twice (a b : ℝ) (u : 0 ≤ a) (v : a ≤ b) :
    a^2/2 ≤ b^2/2 := by gcongr

theorem costs :
    (917:ℝ)/1000 + ((2/5)*(2/3))^2/2 +
    ((917/1000)^2/2)*(((1/5)*(2/3))^2/2) < 96/100 := by norm_num

theorem survival (g a b c d e : ℝ) (u : 965/1000 ≤ g) (v : a+b+c ≤ 96/100)
    (w : 0 ≤ d) (t : 0 ≤ e) : 5/1000 ≤ g-a-b-c+d+e := by linarith

theorem disjoint (x y : ℂ) :
    (x+y)*star (x+y) - x*star x - y*star y = x*star y + y*star x := by
  rw [star_add]
  ring

theorem row (u v x z : ℂ) :
    u*(star v - 2*star x - 2*star z + 2*star u) =
    u*star v - 2*u*star x - 2*u*star z + 2*u*star u := by ring

end CellPair
#print axioms CellPair.clip
#print axioms CellPair.third
#print axioms CellPair.masks
#print axioms CellPair.expansion
#print axioms CellPair.variance
#print axioms CellPair.project
#print axioms CellPair.twice
#print axioms CellPair.costs
#print axioms CellPair.survival
#print axioms CellPair.disjoint
#print axioms CellPair.row
