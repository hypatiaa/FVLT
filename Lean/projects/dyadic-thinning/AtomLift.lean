import Walker
import UniformSplit
namespace AtomLift
open GardenLift
-- Reflection witness. The two other generators act trivially.
def reflect (p : Nat) (x : Int) : Int :=
  if p=5 then -x else if p=2 ∨ p=11 then 1-x else x
def witness : Action Int where
  f := reflect
  undo := by intro p x; unfold reflect; grind
  swap := by
    intro p q h x
    simp [near] at h
    unfold reflect
    grind

theorem rooms :
    30 ∣ 720 ∧ Nat.gcd 5 6 = 1 ∧ Nat.lcm 5 6 = 30 ∧
    385 ∣ 720720 ∧ Nat.gcd 5 77 = 1 ∧ Nat.lcm 5 77 = 385 ∧
    mu 5 = -1 ∧ mu 77 = 1 ∧ mu 6 = 0 := by decide +kernel
-- Starting at 5, first remove 5 or first insert the factors at the right.
theorem paths :
    [5,2,3].foldl toggle 5 = 6 ∧ [2,3,5].foldl toggle 5 = 6 ∧
    [5,7,11].foldl toggle 5 = 77 ∧ [7,11,5].foldl toggle 5 = 77 ∧
    run witness 0 [5,2,3] ≠ run witness 0 [2,3,5] ∧
    run witness 0 [5,7,11] ≠ run witness 0 [7,11,5] := by decide +kernel
#print axioms rooms
#print axioms paths
end AtomLift

