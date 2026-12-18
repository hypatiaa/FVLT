import Returns
import Rule30Encoding

/-! Candidate adapter. Do not edit Returns.lean or replace its finite certificate. -/
namespace GardenLift.Rule30

set_option autoImplicit false
set_option maxHeartbeats 8000000

/-- The same alternating turn law, now using the ordinary infinite CA. -/
def nextIndex (t back : Nat) : Nat :=
  (back + (if caDiff t = t % 2 then 4 else 1)) % 5

/-- Specification, not an efficient evaluator: cell uses a direct recursion.
    The independent executable regression uses a sparse spatial oracle. -/
def generateCA : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, t, back =>
      let next := nextIndex t back
      [2,3,5,7,11][next]?.getD 0 :: generateCA n (t+1) next

/-- Arbitrary horizon, arbitrary starting tick, arbitrary initial back index,
    with the coherent single-seed row at that tick. -/
theorem generate_eq_ca (n t back : Nat) :
    GardenLift.generate n t (row t) back = generateCA n t back := by
  induction n generalizing t back with
  | zero => rfl
  | succ n ih =>
      simp only [GardenLift.generate, generateCA, nextIndex, diff_row,
        ← row_succ, ih]

theorem generate_seed (n : Nat) :
    GardenLift.generate n 0 1 0 = generateCA n 0 0 := by
  exact generate_eq_ca n 0 0

/-- Transfer the published 46-move certificate without computing the
    exponentially recursive specification at large ticks. -/
theorem from_seed_ca : generateCA 46 0 0 = GardenLift.record := by
  calc
    generateCA 46 0 0 = GardenLift.generate 46 0 1 0 := (generate_seed 46).symm
    _ = GardenLift.record := GardenLift.from_seed

/-- The existing presentation-theoretic minimum, transported unchanged. -/
theorem recorded_distance_ca : GardenLift.Minimum (generateCA 46 0 0) 20 := by
  rw [← generate_seed 46]
  exact GardenLift.recorded_distance

#print axioms generate_eq_ca
#print axioms from_seed_ca
#print axioms recorded_distance_ca

end GardenLift.Rule30
