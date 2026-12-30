import CrossProbe

namespace PrimeTwist

theorem isolate (n p k : ℕ) (hp : n ≤ 4*p) (hq : 3*p ≤ n)
    (lo : n < k*p) (hi : 4*(k*p) < 7*n)
    (h2 : k % 2 ≠ 0) (h3 : k % 3 ≠ 0) : k = 5 := by
  have a : 3 < k := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  have b : k < 7 := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  omega

theorem direct (n p k : ℕ) (hp : n < p) (lo : n < k*p)
    (hi : 4*(k*p) < 7*n) : k = 1 := by
  have b : k < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_right p h
    omega
  interval_cases k <;> simp_all

theorem tile (a b c d : ℝ) :
    2*(2*a*c + a*d + b*c + b*d) = 2*((a+b)*(c+d)+a*c) := by
  ring

theorem balanced (a b c d : ℝ) (ha : a+b = 0) (hc : c+d = 0) :
    2*(2*a*c + a*d + b*c + b*d) = 2*a*c := by
  rw [tile, ha, hc]
  ring

def cross (a b c d : ℝ) : ℝ := (a+b)*(c+d)+a*c

theorem splitCore (a b c d r s t u : ℝ) :
    cross a b c d + (cross a b t u + cross r s c d) + cross r s t u =
    cross (a+r) (b+s) (c+t) (d+u) := by
  unfold cross
  ring

theorem residual (a b c d r s t u e : ℝ)
    (ha : |a+r| ≤ e) (hb : |b+s| ≤ e) (hc : |c+t| ≤ e) (hd : |d+u| ≤ e) :
    |cross a b c d + (cross a b t u + cross r s c d) + cross r s t u| ≤ 5*e^2 := by
  rw [splitCore]
  unfold cross
  convert CrossProbe.localCost _ _ _ _ _ hb ha hd hc using 2
  ring

theorem contrast (m w a b c d : ℝ) :
    (w+a+c+8*m^2)-(w+a+d-8*m^2)-(w+b+c-8*m^2)+(w+b+d+8*m^2)
      = 32*m^2 := by
  ring

theorem peak (m w a b c d Z : ℝ)
    (i : |w+a+c+8*m^2| ≤ Z) (j : |w+a+d-8*m^2| ≤ Z)
    (k : |w+b+c-8*m^2| ≤ Z) (l : |w+b+d+8*m^2| ≤ Z) :
    8*m^2 ≤ Z := by
  exact CrossProbe.peak _ _ _ _ _ _ (contrast m w a b c d) i j k l

theorem transfer (m w a b c d Z E : ℝ)
    (i : |w+a+c+8*m^2| ≤ Z+E) (j : |w+a+d-8*m^2| ≤ Z+E)
    (k : |w+b+c-8*m^2| ≤ Z+E) (l : |w+b+d+8*m^2| ≤ Z+E) :
    8*m^2-E ≤ Z := by
  exact sub_le_iff_le_add.mpr (peak m w a b c d (Z+E) i j k l)

end PrimeTwist
#print axioms PrimeTwist.isolate
#print axioms PrimeTwist.direct
#print axioms PrimeTwist.tile
#print axioms PrimeTwist.balanced
#print axioms PrimeTwist.splitCore
#print axioms PrimeTwist.residual
#print axioms PrimeTwist.contrast
#print axioms PrimeTwist.peak
#print axioms PrimeTwist.transfer
