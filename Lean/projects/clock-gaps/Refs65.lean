import Mixed
import Cap
import Cap30
import PrimeLock
import LockCount
import Prime31
open Lean
run_cmd do
  let env ← getEnv
  for k in [``Mixed.identityV, ``Mixed.point, ``Mixed.forcedDiag, ``Mixed.diagV, ``Mixed.affine, ``Mixed.total, ``Mixed.offZero, ``Mixed.sameMixed, ``Mixed.doubleCorr, ``Mixed.oddCut, ``Mixed.direction, ``Mixed.equalCutDirection, ``Mixed.truncSum, ``Mixed.cut_is_first, ``Mixed.shape, ``Mixed.indistinguishable, ``Cap.freeSigns, ``Cap.sharp, ``Cap.noDilation, ``Cap.cycle, ``Cap.phaseObeys, ``Cap.lockedGap, ``Cap.jointSufficient, ``MicaCap30.forced_diag_pos, ``MicaCap30.sq_nonneg_int, ``MicaCap30.shape_holds_for_all_pos, ``MicaCap30.no_dilation_in_dyadic, ``MicaCap30.all_gt_implies_sum_gt, ``MicaCap30.block_pair_sum_via_sign_counts, ``MicaCap30.overload_ge_net, ``PrimeLock.locked, ``PrimeLock.step, ``PrimeLock.overload, ``PrimeLock.normalizedLimit, ``PrimeLock.repeatedTest, ``PrimeLock.sieveTransfer, ``PrimeLock.inverseSquareBudget, ``MicaPrime31.sign_flip_invariance_both_div, ``MicaPrime31.coprime_div_gap_neither_div, ``MicaPrime31.prefix_flip_commutes, ``MicaPrime31.fixed_prefix_periodic_all_pos, ``MicaPrime31.prop52_cost_bound] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Cap", "MicaCap30", "MicaPrime31", "Mixed", "PrimeLock"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"


#print axioms Mixed.identityV
#print axioms Mixed.point
#print axioms Mixed.forcedDiag
#print axioms Mixed.diagV
#print axioms Mixed.affine
#print axioms Mixed.total
#print axioms Mixed.offZero
#print axioms Mixed.sameMixed
#print axioms Mixed.doubleCorr
#print axioms Mixed.oddCut
#print axioms Mixed.direction
#print axioms Mixed.equalCutDirection
#print axioms Mixed.truncSum
#print axioms Mixed.cut_is_first
#print axioms Mixed.shape
#print axioms Mixed.indistinguishable
#print axioms Cap.freeSigns
#print axioms Cap.sharp
#print axioms Cap.noDilation
#print axioms Cap.cycle
#print axioms Cap.phaseObeys
#print axioms Cap.lockedGap
#print axioms Cap.jointSufficient
#print axioms MicaCap30.forced_diag_pos
#print axioms MicaCap30.sq_nonneg_int
#print axioms MicaCap30.shape_holds_for_all_pos
#print axioms MicaCap30.no_dilation_in_dyadic
#print axioms MicaCap30.all_gt_implies_sum_gt
#print axioms MicaCap30.block_pair_sum_via_sign_counts
#print axioms MicaCap30.overload_ge_net
#print axioms PrimeLock.locked
#print axioms PrimeLock.step
#print axioms PrimeLock.overload
#print axioms PrimeLock.normalizedLimit
#print axioms PrimeLock.repeatedTest
#print axioms PrimeLock.sieveTransfer
#print axioms PrimeLock.inverseSquareBudget
#print axioms MicaPrime31.sign_flip_invariance_both_div
#print axioms MicaPrime31.coprime_div_gap_neither_div
#print axioms MicaPrime31.prefix_flip_commutes
#print axioms MicaPrime31.fixed_prefix_periodic_all_pos
#print axioms MicaPrime31.prop52_cost_bound
