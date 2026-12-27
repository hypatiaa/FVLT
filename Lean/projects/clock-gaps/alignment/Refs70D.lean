import Cascade49
import Net49

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Cascade49.card_primeFactors_eq_one_of_tail, ``Cascade49.pairWeight_eq_neg_one_pow, ``Cascade49.empty_kM0_sign_pos, ``Cascade49.empty_kM1_sign_neg, ``Cascade49.overshoot_identity, ``Cascade49.overshoot_iff_gt_two_a, ``Cascade49.overshoot_of_a_zero, ``Cascade49.tail_parity_kM2_flip, ``Net49.crossing_without_net] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "Cascade49", "FilteredPrefixInvolution", "MicaD44", "Net49", "Phase42", "Rect43", "Shift44"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Cascade49.card_primeFactors_eq_one_of_tail
#print axioms Cascade49.pairWeight_eq_neg_one_pow
#print axioms Cascade49.empty_kM0_sign_pos
#print axioms Cascade49.empty_kM1_sign_neg
#print axioms Cascade49.overshoot_identity
#print axioms Cascade49.overshoot_iff_gt_two_a
#print axioms Cascade49.overshoot_of_a_zero
#print axioms Cascade49.tail_parity_kM2_flip
#print axioms Net49.crossing_without_net
