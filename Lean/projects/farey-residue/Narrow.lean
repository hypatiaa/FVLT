import Init
namespace Narrow
def cases : List (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := [(482615921, 21968, 2969, 16071, 2138, 4148, 9766), (919873361, 30329, 4257, 23497, 1594, 6422, 12450), (1247382503, 35318, 4461, 24578, 3700, 6687, 18996), (1673812049, 40912, 6499, 35736, 5500, 9693, 25852), (2305187501, 48012, 6733, 38386, 9684, 11407, 36838), (3267115703, 57158, 6245, 35854, 6922, 10827, 28250)]
theorem followup : cases.length = 6 ∧
 (cases.all fun (x,b,g,c,w,n,base) =>
 decide (b^2 ≤ x ∧ x < (b+1)^2 ∧ c=n+47+4*g ∧ c ≤ b ∧ w < base ∧ base ≤ b)) = true := by decide
#print axioms followup
end Narrow
