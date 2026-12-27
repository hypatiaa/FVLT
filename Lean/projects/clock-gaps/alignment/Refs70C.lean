import Excess49
import Block49
import Second49

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Excess49.sq_mass, ``Excess49.excess, ``Excess49.residual, ``Block49.count_gap, ``Block49.strict, ``Second49.count, ``Second49.lower] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "Block49", "Excess49", "FilteredPrefixInvolution", "MicaD44", "Phase42", "Rect43", "Second49", "Shift44"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Excess49.sq_mass
#print axioms Excess49.excess
#print axioms Excess49.residual
#print axioms Block49.count_gap
#print axioms Block49.strict
#print axioms Second49.count
#print axioms Second49.lower
