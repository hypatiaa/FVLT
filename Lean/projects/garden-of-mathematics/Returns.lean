import Certificate
namespace GardenLift
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

-- Bit t holds the center at tick t. Increasing bit indices point east.
def generate : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n+1, t, row, back =>
    let diff := ((row >>> t) ^^^ (row >>> (t+1))) % 2
    let next := (back + (if diff = t%2 then 4 else 1)) % 5
    let row' := (row <<< 2) ^^^ ((row <<< 1) ||| row)
    [2,3,5,7,11][next]?.getD 0 :: generate n (t+1) row' next

theorem from_seed : generate 46 0 1 0 = record := by decide +kernel

-- Presentation semantics: two words agree in every action of the relations.
def Equivalent (v w : List Nat) : Prop := ∀ (X : Type) (a : Action X) (x : X),
  run a x v = run a x w
def Minimum (w : List Nat) (n : Nat) : Prop :=
  (∃ v, Equivalent v w ∧ v.length = n) ∧ ∀ u, Equivalent u w → n ≤ u.length

theorem reduced_equiv (w : List Nat) : Equivalent (reduce w) w :=
  fun _ a x => sound a x w

theorem twin_distance : Minimum B 8 :=
  ⟨⟨reduce B,reduced_equiv B,eight_upper⟩,fun u h => eight_lower u (h Int test 1)⟩
theorem recorded_distance : Minimum (generate 46 0 1 0) 20 := by
  rw [from_seed]
  exact ⟨⟨reduce record,reduced_equiv record,recording.2.2.2.1⟩,
    fun u h => twenty_lower u (h State cert 34)⟩
theorem first_twin : Equivalent A [] := fun _ a x => closed a x
#print axioms from_seed
#print axioms recorded_distance
#print axioms twin_distance
end GardenLift
