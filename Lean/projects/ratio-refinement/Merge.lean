import Init
namespace PhaseCross
-- Two upper certificates after splitting never cost more than the pooled budget.
theorem mergeBound (x y z w p q : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hp : p*p ≤ x*y) (hq : q*q ≤ z*w) :
    (p+q)*(p+q) ≤ (x+z)*(y+w) := by
  have hh := Int.mul_le_mul hp hq (show 0 ≤ q*q by simpa [Int.pow_succ] using Int.sq_nonneg q) (Int.mul_nonneg hx hy)
  have hs := Int.sq_nonneg (x*w-z*y)
  have hineq : 2*p*q ≤ x*w+z*y := by
    apply Int.le_of_not_gt; intro h
    have h0 := Int.add_nonneg (Int.mul_nonneg hx hw) (Int.mul_nonneg hz hy)
    have h1 := Int.mul_lt_mul_of_pos_right h (show 0 < 2*p*q by omega)
    have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) h0
    have h3 : (2*p*q)*(2*p*q) ≤ (x*w+z*y)*(x*w+z*y) := by grind
    omega
  grind
end PhaseCross
#print axioms PhaseCross.mergeBound


