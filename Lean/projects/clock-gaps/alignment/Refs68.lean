import Rect43
import Layer43
import Gate43
import Parity43
import D43

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Rect43.expand, ``Rect43.spaced, ``Rect43.partition, ``Rect43.occupied, ``Rect43.bound, ``Rect43.layer, ``Rect43.easy, ``Rect43.strict, ``Rect43.actual, ``Rect43.parity, ``Rect43.by_count, ``Rect43.positive_only, ``MicaD43.sq_nonneg, ``MicaD43.markov_sum_bound, ``MicaD43.markov_exception_cap, ``MicaD43.same_residue_part_of_F_sq, ``MicaD43.harmonic_interference_identity] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "MicaD43", "Phase42", "Rect43"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Rect43.expand
#print axioms Rect43.spaced
#print axioms Rect43.partition
#print axioms Rect43.occupied
#print axioms Rect43.bound
#print axioms Rect43.layer
#print axioms Rect43.easy
#print axioms Rect43.strict
#print axioms Rect43.actual
#print axioms Rect43.parity
#print axioms Rect43.by_count
#print axioms Rect43.positive_only
#print axioms MicaD43.sq_nonneg
#print axioms MicaD43.markov_sum_bound
#print axioms MicaD43.markov_exception_cap
#print axioms MicaD43.same_residue_part_of_F_sq
#print axioms MicaD43.harmonic_interference_identity
