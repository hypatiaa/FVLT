import LoopSix
namespace WindCap.Center
def reflected (q r : ℕ) : Prop := q%72+r%72=71
def aligned (d q : ℕ) : Prop := (d+2*q+1)%6=0
theorem teeth (N a b : ℤ) : (N*a-b)+(N*a+b)=2*N*a := by ring
theorem teethClose (N a b : ℤ) : 2*N ∣ (N*a-b)+(N*a+b) :=
  ⟨a, teeth N a b⟩
theorem centered (q r : ℕ) :
    reflected q r ↔ ((2*q+1)+(2*r+1))%144=0 := by
  unfold reflected
  omega
theorem sixOnly (q r : ℕ) (h : (q+r)%6=0) : ¬ reflected q r := by
  unfold reflected
  omega
theorem bridge (d j q r : ℕ) (hd : aligned d q) (hj : aligned j r)
    (h : reflected q r) : (d+j)%6=0 := by
  unfold aligned at *
  unfold reflected at *
  omega
theorem missing (d j q r : ℕ) (hd : aligned d q) (hj : aligned j r)
    (h : (d+j)%6=0) : reflected q r ↔ ((q+r+1)/3)%24=0 := by
  unfold aligned at *
  unfold reflected
  omega
theorem liftChoices : aligned 1 2 ∧ aligned 5 0 ∧ aligned 5 69 ∧
    ¬ reflected 2 0 ∧ reflected 2 69 := by
  unfold aligned reflected
  decide
theorem fold (q r : ℕ) (h : reflected q r) :
    idx q = idx r ∧ (q%72 < 36 ↔ ¬ r%72 < 36) := by
  refine ⟨LoopSix.reflected q r h, ?_⟩
  unfold reflected at h
  omega
#print axioms teethClose
#print axioms centered
#print axioms sixOnly
#print axioms bridge
#print axioms missing
#print axioms liftChoices
#print axioms fold
end WindCap.Center
namespace WindCap.Center
theorem addresses (q r : ℕ) (h : reflected q r) :
    ∃ b : ℤ, (2*(q%72:ℕ) + 1 : ℤ) = 72-b ∧ (2*(r%72:ℕ)+1 : ℤ) = 72+b := by
  unfold reflected at h
  refine ⟨71-2*(q%72:ℕ), ?_, ?_⟩ <;> omega
def oriented (q : ℕ) (z : ℤ) := if q%72 < 36 then z else -z
theorem signedProduct (q r : ℕ) (h : reflected q r) (z y : ℤ) :
    oriented q z * oriented r y = -(z*y) := by
  have a := (fold q r h).2
  unfold oriented
  split_ifs <;> first | omega | ring
theorem remainderBound (q r : ℕ) (h : reflected q r) (z y : ℤ)
    (hz : 32 < |z|) (hy : |y| ≤ 32) :
    oriented q z + oriented r y ≠ 0 := by
  have a := (fold q r h).2
  unfold oriented
  simp only [abs_le] at hy
  rcases lt_abs.mp hz with hz | hz <;> split_ifs <;> omega
#print axioms addresses
#print axioms signedProduct
#print axioms remainderBound
end WindCap.Center
