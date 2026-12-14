import Init.Omega
namespace Routing2587
theorem node (p n a b k : Nat) (mass : 2*k + (p : Int) - n ≤ p+n) (mass' : 2*k + (n : Int) - p ≤ p+n) (cost : a+b ≤ k) :
 a ≤ p ∧ b ≤ n ∧ ((p-a : Nat) : Int) - (n-b : Nat) = (p : Int)-n + ((b : Int)-a) ∧
 (p-a-min (p-a) (n-b) = 0 ∨ n-b-min (p-a) (n-b) = 0) := by omega
#print axioms node
end Routing2587