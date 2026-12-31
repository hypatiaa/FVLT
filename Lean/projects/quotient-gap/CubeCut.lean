import OneProduct

namespace CubeCut

theorem cap (x y z t : ℝ) (ht : 0 < t) (hx : t < x) (hy : t < y)
    (hz : t < z) : t^3 < x*y*z := by
  calc
    t^3 = t*t*t := by ring
    _ < x*y*z := by gcongr

theorem rigid (s : Finset ℕ) (f g : ℕ → ℤ)
    (h : ∀ i ∈ s, g i ≤ f i)
    (eq : ∑ i ∈ s, g i = ∑ i ∈ s, f i) :
    ∀ i ∈ s, g i = f i := by
  intro i hi
  by_contra ne
  have lt := Finset.sum_lt_sum h ⟨i, hi, lt_of_le_of_ne (h i hi) ne⟩
  exact lt.ne eq

theorem twoBlocks (m b c : ℝ) (h : m=b+c) :
    4*(m*m+b*b+c*c-2*m*b-2*m*c+2*b*c) = 0 := by
  rw [h]
  ring

theorem block (m b c u v : ℝ) (h : m=b+c) :
    4*(m*m+(1+u)*b*b+c*c-2*(1+v)*m*b-2*m*c+2*b*c)
     = 4*u*b^2 - 8*v*m*b := by
  rw [h]
  ring

theorem cross (x y : ℝ) (hx : x ≤ 0) (hy : 0 ≤ y) (d : ℝ)
    (hd : y - x ≤ d) : |y| ≤ d := by
  rw [abs_of_nonneg hy]
  linarith

theorem positive (W X b : ℝ)
    (h : |W + 2*X| ≤ b^2) :
    3*b^2 ≤ W + 2*X + 4*b^2 := by
  have := (abs_le.mp h).1
  linarith

theorem negative (W X m b : ℝ) (hb : 0 ≤ b) (hm : b ≤ m)
    (h : |W + 2*X| ≤ b^2) :
    W + 2*X - 8*m*b ≤ -7*b^2 := by
  have := (abs_le.mp h).2
  nlinarith
end CubeCut
#print axioms CubeCut.cap
#print axioms CubeCut.rigid
#print axioms CubeCut.twoBlocks
#print axioms CubeCut.block
#print axioms CubeCut.cross
#print axioms CubeCut.positive
#print axioms CubeCut.negative
