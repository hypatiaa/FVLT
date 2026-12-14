import Init.Omega
namespace Knot2587
theorem twoCuts (p : Nat → Int) (x : Nat) :
 p x - p (x/2) - p (x/3) + p (x/6) = (p x - p (x/2)) - (p (x/3) - p (x/3/2)) := by
 rw [Nat.div_div_eq_div_mul]; change _ = _ - (_ - p (x/6)); omega
theorem shared (v : Nat → Int) (x : Nat) :
 5*v x - v (2*x) - v (3*x) = (2*v x-v (2*x)) + (3*v x-v (3*x)) := by omega
#print axioms twoCuts
#print axioms shared
end Knot2587
