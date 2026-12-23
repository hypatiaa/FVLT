import Init
namespace TableTrial
structure Case where
  x : Nat
  cap : Nat
  rows : Nat
  groups : Nat
  width : Nat
  bytes : Nat
def cases : List Case := [
  ⟨73109413, 8550, 1768, 762, 3656, 12192⟩,
  ⟨98321267, 9915, 1919, 770, 4482, 12320⟩,
  ⟨127410679, 11287, 2081, 1015, 6584, 16240⟩,
  ⟨169038419, 13001, 2036, 914, 6330, 14624⟩,
  ⟨241903817, 15553, 3297, 1297, 11612, 20752⟩,
  ⟨353041357, 18789, 3611, 1524, 14894, 24384⟩]
def bill (words : Nat) (r : Case) := r.rows + words*r.groups
def fits (r : Case) : Bool :=
 decide (r.cap^2 ≤ r.x ∧ r.x < (r.cap+1)^2 ∧ r.groups ≤ r.rows ∧
   r.bytes = 16*r.groups ∧ r.width ≤ r.cap ∧
   bill 4 r ≤ r.cap ∧ bill 2 r ≤ r.cap)
def additive (words : Nat) :=
 (cases.filter fun r => bill words r + r.width ≤ r.cap).length
theorem six :
 cases.length = 6 ∧ cases.all fits = true ∧
 additive 4 = 3 ∧ additive 2 = 4 := by decide
end TableTrial
#print axioms TableTrial.six
