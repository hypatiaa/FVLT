import Init
namespace Stress
-- Each exact endpoint is rounded inward by less than two units.
theorem loss (m lo hi z E : Int)
 (l : m*lo ≤ z-E+2*m) (u : z+E-2*m ≤ m*hi) :
 2*E ≤ m*(hi-lo)+4*m := by
 rw [Int.mul_sub]
 omega
theorem obstruction (width cap R g : Nat)
 (bound : 6*R ≤ 64*width+256*g)
 (large : 64*cap+256*g < 6*R) : cap < width := by omega
theorem noPackingRescue (width cap n g : Nat) (h : cap < width) :
 ¬ ∃ w : Nat, width ≤ cap ∧ n+w*g ≤ cap := by
 intro ⟨w,hw,_⟩
 omega
#print axioms loss
#print axioms obstruction
#print axioms noPackingRescue
def good (x cap n g w R : Nat) := decide (
 cap^2 ≤ x ∧ x < (cap+1)^2 ∧ n+4*g ≤ cap ∧ n+2*g ≤ cap ∧
 64*w ≤ 6*R ∧ 6*R ≤ 64*w+256*g)
theorem extension :
 good 490071113 22137 4126 1620 18796 228566 = true ∧
 good 719320417 26820 5744 1917 26546 317435 = true ∧
 good 1049021083 32388 7095 2152 34200 403176 = true ∧
 18796 ≤ 22137 ∧ 26546+274 = 26820 ∧ 32388+1812 = 34200 := by decide
theorem failure : ¬ ∃ w : Nat, 34200 ≤ 32388 ∧ 7095+w*2152 ≤ 32388 :=
 noPackingRescue _ _ _ _ (by decide)
#print axioms extension
#print axioms failure
end Stress
