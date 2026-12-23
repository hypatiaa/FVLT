import Walker
import DivRows
import DirectTail
namespace LiftVernier
open GardenLift Garcia.DivRows DirectTail

-- Every mirror reverses orientation, independently of its label.
def orientation : Action Int where
  f := fun _ x => -x
  undo := by intros; simp
  swap := by intros; rfl
def sign (w : List Nat) := run orientation 1 w
theorem parityWord (w : List Nat) : sign w = (-1:Int)^w.length := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change -sign w = _
    rw [ih,List.length_cons,Int.pow_succ]
    simp
theorem reduced (w : List Nat) : sign (reduce w) = sign w := sound orientation 1 w
theorem bothPaths (u v : List Nat) : sign (u++v) = sign (v++u) := by
  rw [parityWord,parityWord,List.length_append,List.length_append,Nat.add_comm]

def clock (x d e : Nat) := (6*x/(d*e))%72
def gears (q : Nat) := (q%8,q%9)
def readout (g : Nat × Nat) := K ((9*g.1+64*g.2)%72)
theorem gearsExact : ∀ q : Fin 72, readout (gears q.val) = K q.val := by decide +kernel
def decode (x d e : Nat) (w : List Nat) := sign w * readout (gears (clock x d e))
theorem recover (x d e : Nat) (w : List Nat) (he : mu e ≠ 0)
    (hw : w.length = omegaCount e) :
    mu d * decode x d e w = val x d e := by
  have h := gearsExact ⟨clock x d e,Nat.mod_lt _ (by decide)⟩
  unfold decode val
  rw [parityWord,hw,signOf e he,h,Int.mul_assoc]
  rfl

def charge (x : Nat) := (val x 5 11 + val x 5 35)^2
def visible (x : Nat) := ((val x 5 11).natAbs,(val x 5 35).natAbs)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem twin :
    hgt 438 = 36 ∧ hgt 550 = 40 ∧
    5 ∈ ds 438 ∧ 5 ∈ ds 550 ∧
    11 ∈ ds 438 ∧ 11 ∈ ds 550 ∧ 35 ∈ ds 438 ∧ 35 ∈ ds 550 ∧
    eligible 438 5 11 ∧ eligible 438 5 35 ∧ eligible 550 5 11 ∧ eligible 550 5 35 ∧
    visible 438 = (4,3) ∧ visible 550 = (4,3) ∧
    charge 438 = 49 ∧ charge 550 = 1 := by decide +kernel
theorem sameGeometry {X : Type} (geometry : List Nat → List Nat → X)
    (bound : X → Nat × Nat → Int)
    (valid : ∀ x ∈ [438,550], charge x ≤ bound (geometry [11,5,7] [5,7,11]) (visible x)) :
    49 ≤ bound (geometry [11,5,7] [5,7,11]) (visible 550) := by
  have h := valid 438 (by simp)
  rw [show charge 438 = 49 by decide +kernel, show visible 438 = visible 550 by decide +kernel] at h
  exact h
#print axioms reduced
#print axioms bothPaths
#print axioms recover
#print axioms twin
#print axioms sameGeometry
end LiftVernier

