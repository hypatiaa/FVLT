import Init
namespace Unsplit
def controls : List (Nat × Nat × Nat × Nat × Nat) := [(176549213, 13287, 2849, 1386, 3874), (368715233, 19201, 4514, 2253, 6282), (587409617, 24236, 5245, 2416, 8098), (822953471, 28687, 6578, 3152, 14698), (1043189027, 32298, 6848, 3106, 14090), (1310728319, 36203, 7148, 3221, 22762)]
theorem noSplit : controls.length = 6 ∧
 (controls.all fun (x,b,n,g,w) => decide
 (b^2 ≤ x ∧ x < (b+1)^2 ∧ n+47+4*g ≤ b ∧ 2*n+94+4*g ≤ b ∧ w ≤ b)) = true := by decide
#print axioms noSplit
end Unsplit
