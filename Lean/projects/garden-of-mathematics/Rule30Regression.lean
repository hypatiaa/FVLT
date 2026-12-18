import Rule30Generate

/-! Candidate regression declarations. Small concrete tests use kernel
    reduction; the 46-move CA equality uses the bridge, not exponential
    evaluation of the cell specification. -/
namespace GardenLift.Rule30

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

example : (List.range 8).map (fun i =>
    localRule (i.testBit 2) (i.testBit 1) (i.testBit 0)) =
    [false,true,true,true,true,false,false,false] := by decide +kernel

example : (List.range 7).map row = [1,7,19,123,275,1915,4627] := by decide +kernel
example : zbit 1 (-1) = false := by decide +kernel
example : zbit 1 0 = true := by decide +kernel
example : zbit (step 1) (-1) = false := by decide +kernel
example : cell 2 (-1) = true ∧ cell 2 1 = false := by decide +kernel
example : cell 4 (-5) = false ∧ cell 4 5 = false := by decide +kernel
example : cell 4 (-4) = true ∧ cell 4 4 = true := by decide +kernel
example : (List.range 5).map (fun k : Nat => cell 2 ((k : Int)-2)) =
    [true,true,false,false,true] := by decide +kernel
example : generateCA 0 100 9 = [] := rfl
example : generateCA 4 0 0 = [3,5,3,5] := by decide +kernel
example : generateCA 4 2 7 = GardenLift.generate 4 2 (row 2) 7 :=
  (generate_eq_ca 4 2 7).symm
example : ∀ (t : Nat) (j : Int), zbit (row t) ((t : Int)+j) = cell t j := encode_all
example : generateCA 46 0 0 = GardenLift.record := from_seed_ca
example : GardenLift.Minimum (generateCA 46 0 0) 20 := recorded_distance_ca

end GardenLift.Rule30

