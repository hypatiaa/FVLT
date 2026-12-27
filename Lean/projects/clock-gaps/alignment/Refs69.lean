import Third44
import Square44
import Sparse44
import Bulk44
import Window44
import Merge44
import D44

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Shift44.corner, ``Shift44.units, ``Shift44.support, ``Shift44.physical, ``Shift44.commute, ``Shift44.defect, ``Shift44.nonsquare, ``Shift44.horizontal, ``Shift44.noToggle, ``Shift44.small, ``Shift44.few, ``Shift44.sparse, ``Shift44.split, ``Shift44.transfer, ``Shift44.windowCS, ``Shift44.windows, ``Shift44.windowGate, ``Shift44.merge, ``Shift44.scale, ``MicaD44.vertical_shift_identity, ``MicaD44.parity_vertical_partition, ``MicaD44.reduced_to_physical_block_diff, ``MicaD44.cs_window_transfer_to_markov] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "MicaD44", "Phase42", "Rect43", "Shift44"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Shift44.corner
#print axioms Shift44.units
#print axioms Shift44.support
#print axioms Shift44.physical
#print axioms Shift44.commute
#print axioms Shift44.defect
#print axioms Shift44.nonsquare
#print axioms Shift44.horizontal
#print axioms Shift44.noToggle
#print axioms Shift44.small
#print axioms Shift44.few
#print axioms Shift44.sparse
#print axioms Shift44.split
#print axioms Shift44.transfer
#print axioms Shift44.windowCS
#print axioms Shift44.windows
#print axioms Shift44.windowGate
#print axioms Shift44.merge
#print axioms Shift44.scale
#print axioms MicaD44.vertical_shift_identity
#print axioms MicaD44.parity_vertical_partition
#print axioms MicaD44.reduced_to_physical_block_diff
#print axioms MicaD44.cs_window_transfer_to_markov
