import Shift
import Cut
import Last
import Fixed
import Transfer
import Mix
import Bridge
import Aligned
import Positive
import Orbit32
import Repay33
import Bsd34
import Mix35
import Pos36
import Pooled
import Pc37

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Shift.exposure, ``Shift.drift, ``Shift.successive, ``Shift.exceptionCover, ``Shift.cut, ``Last.lastPrime, ``Last.prior, ``Last.member, ``Last.plus, ``Last.minus, ``Last.lastRise, ``Last.small, ``Last.below, ``Last.unitW, ``Last.safeRise, ``Fixed.local5, ``Fixed.local7, ``Fixed.aligned, ``Fixed.joint, ``Fixed.centered, ``Transfer.splitPair, ``Transfer.act, ``Transfer.constantMode, ``Transfer.independent, ``Transfer.nonzeroResidues, ``Transfer.centeredKernel, ``Transfer.blockRank, ``Mix.result, ``Mix.value_eq, ``Mix.exact, ``Mix.aligned, ``Mix.signedResidual, ``Positive.edge, ``Positive.properComposite, ``Positive.gram, ``Positive.mass, ``Positive.signedTest, ``Positive.forcedMixed, ``Positive.obstruction, ``MicaOrbit32.single_prime_step_exact, ``MicaOrbit32.single_prime_step_stall_iff, ``MicaOrbit32.single_prime_step_strict_increase_iff, ``MicaOrbit32.worst_gap_promotion, ``MicaOrbit32.parity_rotation_half_turn_all_pos, ``MicaOrbit32.parity_rotation_pair_all_pos, ``MicaOrbit32.count_cap_does_not_imply_joint_cap, ``MicaOrbit33.debtStep_eq_accounting, ``MicaOrbit33.stepLedger_preserves, ``MicaOrbit33.foldl_preserves, ``MicaOrbit33.lindley_and_conservation, ``MicaOrbit33.full_repayment_iff_final_is_min, ``MicaOrbit33.cap_excess_zero_with_positive_debt, ``MicaBsd34.prime_pair_no_cancellation, ``MicaBsd34.composite_mixing_forced, ``MicaBsd34.smooth_ck_blowup_beats_sqrt, ``MicaBsd34.smoothing_loss_nonneg, ``MicaMix35.raw_g_gt_1_composite, ``MicaMix35.mean_field_1m2p1_identity, ``MicaMix35.balanced_forces_pc_neg_cc_pos, ``MicaMix35.pc_neg_cc_pos_insufficient_for_cap, ``MicaMix35.exact_F_le_0_implies_not_exc, ``MicaPos36.sq_nonneg, ``MicaPos36.sumSqList_nonneg, ``MicaPos36.cs_step, ``MicaPos36.cauchy_schwarz_blocks, ``MicaPos36.sumPairsDoubled_eq, ``MicaPos36.aggregated_prime_pairs_lower_bound, ``MicaPos36.pp_exemption_budget_contradiction, ``MicaPos36.true_pos_count_identity, ``Pooled.coprimePrime, ``Pooled.mixedBlock, ``Pooled.necessary, ``Pooled.poolingFails, ``MicaPc37.failure_partition_exact, ``MicaPc37.prime_flip_invariance_of_H, ``MicaPc37.comp_pos_unrepaid_despite_pc_neg, ``MicaPc37.same_gap_offset_equiv_F_cap] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Fixed", "Last", "MicaBsd34", "MicaMix35", "MicaOrbit32", "MicaOrbit33", "MicaPc37", "MicaPos36", "Mix", "Pooled", "Positive", "Shift", "Transfer"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Shift.exposure
#print axioms Shift.drift
#print axioms Shift.successive
#print axioms Shift.exceptionCover
#print axioms Shift.cut
#print axioms Last.lastPrime
#print axioms Last.prior
#print axioms Last.member
#print axioms Last.plus
#print axioms Last.minus
#print axioms Last.lastRise
#print axioms Last.small
#print axioms Last.below
#print axioms Last.unitW
#print axioms Last.safeRise
#print axioms Fixed.local5
#print axioms Fixed.local7
#print axioms Fixed.aligned
#print axioms Fixed.joint
#print axioms Fixed.centered
#print axioms Transfer.splitPair
#print axioms Transfer.act
#print axioms Transfer.constantMode
#print axioms Transfer.independent
#print axioms Transfer.nonzeroResidues
#print axioms Transfer.centeredKernel
#print axioms Transfer.blockRank
#print axioms Mix.result
#print axioms Mix.value_eq
#print axioms Mix.exact
#print axioms Mix.aligned
#print axioms Mix.signedResidual
#print axioms Positive.edge
#print axioms Positive.properComposite
#print axioms Positive.gram
#print axioms Positive.mass
#print axioms Positive.signedTest
#print axioms Positive.forcedMixed
#print axioms Positive.obstruction
#print axioms MicaOrbit32.single_prime_step_exact
#print axioms MicaOrbit32.single_prime_step_stall_iff
#print axioms MicaOrbit32.single_prime_step_strict_increase_iff
#print axioms MicaOrbit32.worst_gap_promotion
#print axioms MicaOrbit32.parity_rotation_half_turn_all_pos
#print axioms MicaOrbit32.parity_rotation_pair_all_pos
#print axioms MicaOrbit32.count_cap_does_not_imply_joint_cap
#print axioms MicaOrbit33.debtStep_eq_accounting
#print axioms MicaOrbit33.stepLedger_preserves
#print axioms MicaOrbit33.foldl_preserves
#print axioms MicaOrbit33.lindley_and_conservation
#print axioms MicaOrbit33.full_repayment_iff_final_is_min
#print axioms MicaOrbit33.cap_excess_zero_with_positive_debt
#print axioms MicaBsd34.prime_pair_no_cancellation
#print axioms MicaBsd34.composite_mixing_forced
#print axioms MicaBsd34.smooth_ck_blowup_beats_sqrt
#print axioms MicaBsd34.smoothing_loss_nonneg
#print axioms MicaMix35.raw_g_gt_1_composite
#print axioms MicaMix35.mean_field_1m2p1_identity
#print axioms MicaMix35.balanced_forces_pc_neg_cc_pos
#print axioms MicaMix35.pc_neg_cc_pos_insufficient_for_cap
#print axioms MicaMix35.exact_F_le_0_implies_not_exc
#print axioms MicaPos36.sq_nonneg
#print axioms MicaPos36.sumSqList_nonneg
#print axioms MicaPos36.cs_step
#print axioms MicaPos36.cauchy_schwarz_blocks
#print axioms MicaPos36.sumPairsDoubled_eq
#print axioms MicaPos36.aggregated_prime_pairs_lower_bound
#print axioms MicaPos36.pp_exemption_budget_contradiction
#print axioms MicaPos36.true_pos_count_identity
#print axioms Pooled.coprimePrime
#print axioms Pooled.mixedBlock
#print axioms Pooled.necessary
#print axioms Pooled.poolingFails
#print axioms MicaPc37.failure_partition_exact
#print axioms MicaPc37.prime_flip_invariance_of_H
#print axioms MicaPc37.comp_pos_unrepaid_despite_pc_neg
#print axioms MicaPc37.same_gap_offset_equiv_F_cap
