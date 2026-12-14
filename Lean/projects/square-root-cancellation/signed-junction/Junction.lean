import Init.Omega
namespace Junction2587
def span (x w q : Nat) := min x (2*(x-w*q))
theorem short2 (x w q : Nat) (h : 2*(w*q) ≤ x) : span (2*x) w q = 2*span x w q := by unfold span; omega
theorem short3 (x w q : Nat) (h : 2*(w*q) ≤ x) : span (3*x) w q = 3*span x w q := by unfold span; omega
theorem floors (x q w : Nat) : x / (2*q) = (x/2)/q ∧ x/(w*q) = (x/w)/q := by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; exact ⟨rfl,rfl⟩
#print axioms short2
#print axioms short3
#print axioms floors
end Junction2587
