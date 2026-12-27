import Prime46
import Tail46
import Crowd46
import Price46
import Cross46
import Prefix47
import Rough47
import Support47
import Pair47
import Constant47
import Coupling47
import Cell48
import Factor48
import Medium48
import Split48

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Prime46.exclude, ``Prime46.gate, ``Tail46.one, ``Tail46.count, ``Tail46.compare, ``Tail46.value, ``Tail46.both, ``Tail46.side, ``Tail46.positive, ``Crowd46.crowd, ``Crowd46.exceeds, ``Price46.deficit, ``Price46.price, ``Price46.smooth2, ``Price46.smooth10, ``Cross46.obstruction, ``Prefix47.regroup, ``Prefix47.empty_bound, ``Prefix47.split, ``Rough47.lower, ``Rough47.need, ``Support47.avoid, ``Support47.valid, ``Support47.empty, ``Pair47.expand, ``Pair47.counted, ``Constant47.gap, ``Coupling47.necessary, ``Cell48.correct, ``Cell48.cell, ``Cell48.local_gain, ``Cell48.signs, ``Factor48.strip, ``Factor48.singleton, ``Medium48.prime_rest, ``Medium48.zero_row, ``Medium48.one_row, ``Medium48.cross, ``Split48.book, ``Split48.invariant, ``Split48.failure] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "Cell48", "Constant47", "Coupling47", "Cross46", "Crowd46", "Factor48", "FilteredPrefixInvolution", "Medium48", "MicaD44", "Pair47", "Phase42", "Prefix47", "Price46", "Prime46", "Rect43", "Rough47", "Shift44", "Split48", "Support47", "Tail46"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Prime46.exclude
#print axioms Prime46.gate
#print axioms Tail46.one
#print axioms Tail46.count
#print axioms Tail46.compare
#print axioms Tail46.value
#print axioms Tail46.both
#print axioms Tail46.side
#print axioms Tail46.positive
#print axioms Crowd46.crowd
#print axioms Crowd46.exceeds
#print axioms Price46.deficit
#print axioms Price46.price
#print axioms Price46.smooth2
#print axioms Price46.smooth10
#print axioms Cross46.obstruction
#print axioms Prefix47.regroup
#print axioms Prefix47.empty_bound
#print axioms Prefix47.split
#print axioms Rough47.lower
#print axioms Rough47.need
#print axioms Support47.avoid
#print axioms Support47.valid
#print axioms Support47.empty
#print axioms Pair47.expand
#print axioms Pair47.counted
#print axioms Constant47.gap
#print axioms Coupling47.necessary
#print axioms Cell48.correct
#print axioms Cell48.cell
#print axioms Cell48.local_gain
#print axioms Cell48.signs
#print axioms Factor48.strip
#print axioms Factor48.singleton
#print axioms Medium48.prime_rest
#print axioms Medium48.zero_row
#print axioms Medium48.one_row
#print axioms Medium48.cross
#print axioms Split48.book
#print axioms Split48.invariant
#print axioms Split48.failure
