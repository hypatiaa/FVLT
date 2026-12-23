import Init
namespace Trial
def cases : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
(832976219,28861,6112,2359,23258,22932),
(927413503,30453,6631,2375,24756,24470),
(1013725691,31839,7129,2532,25534,25336),
(1123054729,33512,7434,2775,37362,37346),
(1259813371,35493,6539,2505,29996,29652),
(1437158093,37909,9084,3016,38760,38760)]

theorem result :
 cases.length = 6 ∧
 (cases.all fun (x,b,n,g,w,r) => decide (b^2 ≤ x ∧ x < (b+1)^2 ∧
 2*n+65+4*g ≤ b ∧ r ≤ w)) = true ∧
 (cases.filter fun (_,b,_,_,w,_) => w ≤ b).length = 4 ∧
 (cases.filter fun (_,_,_,_,w,r) => r < w).length = 5 := by decide
theorem later :
 33336 ≤ 33512 ∧ 26581 ≤ 33512 ∧ 37792 ≤ 37909 ∧ 30477 ≤ 37909 := by decide
#print axioms result
#print axioms later
end Trial
