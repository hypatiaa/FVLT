import Variance49

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Variance49.count_alone_fails, ``Variance49.net_floor] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "FilteredPrefixInvolution", "MicaD44", "Phase42", "Rect43", "Shift44", "Variance49"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Variance49.count_alone_fails
#print axioms Variance49.net_floor
