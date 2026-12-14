import Init.Omega
namespace Routing2587
-- Two opposite rows would have identical cofactor m only if both m*d and m*d*p lie in the same dyadic band.
theorem different {X q r m n d p : Nat} (hq : X / 2 < q) (hr : r ≤ X)
    (a : q = m*d) (b : r = n*(d*p)) (hp : 2 ≤ p) : m ≠ n := by
  intro h
  subst n
  rw [← Nat.mul_assoc, ← a] at b
  have h2 := Nat.mul_le_mul_left q hp
  omega
-- When child demands are covered, the remaining pairs are wholly internal.
theorem reserve {P N A B : Nat} (hp : A+B ≤ min P N) :
    A ≤ P ∧ B ≤ N ∧ (P-A)+(N-B)+A+B = P+N ∧
    ((P-A : Nat) : Int) - ((N-B : Nat) : Int) = (P : Int)-N+((B : Int)-A) := by omega
#print axioms different
#print axioms reserve
end Routing2587
