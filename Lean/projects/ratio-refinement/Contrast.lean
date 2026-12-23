import Init
def cost (ns : List Nat) := 420 + ns.sum
theorem contrast :
    let x := 2747079
    let wide := cost [420,420,338,60]
    let weighted := cost [420,420,246,77,12,1]
    1657^2 ≤ x ∧ x < 1658^2 ∧ wide = 1658 ∧ weighted = 1596 ∧
    weighted^2 ≤ x ∧ x < wide^2 ∧
    (0:Nat) < 26 ∧ 26 ≤ 476 ∧ 476 ≤ 684 ∧ 684 - 26 ≤ 1657 ∧
    (0:Nat) < 6 ∧ 6 ≤ 476 ∧ 476 ≤ 690 ∧ 690 - 6 ≤ 1657 := by decide
#print axioms contrast
