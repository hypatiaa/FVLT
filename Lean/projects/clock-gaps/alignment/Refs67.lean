import Margin
import PrimeGate
import Actual
import Ratio38
import A39
import Trim
import Mask
import Growth
import D40
import Align
import Fiber
import Mass
import D41
import Cost42
import D42
import Energy42
import Phase42
import Top42

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Ratio38.edgeSize, ``Ratio38.primeRead, ``Ratio38.slots, ``Ratio38.edgeBudget, ``Ratio38.narrowEnough, ``PrimeGate.oneSide, ``PrimeGate.primeError, ``Actual.components, ``Actual.identity, ``Actual.logarithmic, ``Actual.boundary, ``MicaRatio38.gapwise_A_plus_D_eq_F, ``MicaRatio38.prime_conditioned_neighbor_identity, ``MicaRatio38.abs_sum_implies_F_le_B, ``MicaRatio38.abs_sum_strictly_stronger_than_F, ``MicaA39.two_direction_triangle_bound, ``MicaA39.same_sign_no_between_cancellation, ``MicaA39.comp_pos_saturates_direction_bound, ``MicaA39.boundary_unsigned_beats_budget, ``Trim39.lost, ``Trim39.trim, ``Trim39.read, ``Trim39.bridge, ``Mask40.pair, ``Mask40.reduction, ``Mask40.sparse, ``Mask40.removeLarge, ``Gap40.growing, ``Gap40.noRate, ``MicaD40.D_eq_F_minus_A, ``MicaD40.D_and_A_imply_F_cap, ``MicaD40.comp_pos_D_breaks_cap, ``MicaD40.log_rate_exceeds_power_cap, ``Align41.exactCross, ``Fiber41.bandUnit, ``Fiber41.vanish, ``Fiber41.fiber, ``Fiber41.noShared, ``Arc41.phase, ``Arc41.support, ``Arc41.mass, ``MicaD41.block_alignment_exact_split, ``MicaD41.mask40_crossing_exceeds_budget, ``MicaD41.lt_two_pow, ``MicaD41.diagonal_linear_cannot_cover_exponential, ``MicaD41.negative_shift_det_nonzero, ``Phase42.geom, ``Phase42.chord, ``Phase42.small, ``Phase42.symCost, ``Phase42.total, ``MicaD42.block_alignment_iff_mod_lt, ``MicaD42.principal_plus_harmonic_split, ``MicaD42.kernel_l1_bound_from_max_mode, ``MicaD42.flat_units_zero_high_cond, ``Phase42.energy, ``Phase42.same, ``Phase42.expansion, ``Phase42.diagonal, ``Phase42.retain, ``Phase42.actual, ``Phase42.budget, ``Phase42.halfChar, ``Phase42.flip, ``Phase42.top] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "Align41", "Arc41", "Fiber41", "Gap40", "Mask40", "MicaA39", "MicaD40", "MicaD41", "MicaD42", "MicaRatio38", "Phase42", "PrimeGate", "Ratio38", "Trim39"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Ratio38.edgeSize
#print axioms Ratio38.primeRead
#print axioms Ratio38.slots
#print axioms Ratio38.edgeBudget
#print axioms Ratio38.narrowEnough
#print axioms PrimeGate.oneSide
#print axioms PrimeGate.primeError
#print axioms Actual.components
#print axioms Actual.identity
#print axioms Actual.logarithmic
#print axioms Actual.boundary
#print axioms MicaRatio38.gapwise_A_plus_D_eq_F
#print axioms MicaRatio38.prime_conditioned_neighbor_identity
#print axioms MicaRatio38.abs_sum_implies_F_le_B
#print axioms MicaRatio38.abs_sum_strictly_stronger_than_F
#print axioms MicaA39.two_direction_triangle_bound
#print axioms MicaA39.same_sign_no_between_cancellation
#print axioms MicaA39.comp_pos_saturates_direction_bound
#print axioms MicaA39.boundary_unsigned_beats_budget
#print axioms Trim39.lost
#print axioms Trim39.trim
#print axioms Trim39.read
#print axioms Trim39.bridge
#print axioms Mask40.pair
#print axioms Mask40.reduction
#print axioms Mask40.sparse
#print axioms Mask40.removeLarge
#print axioms Gap40.growing
#print axioms Gap40.noRate
#print axioms MicaD40.D_eq_F_minus_A
#print axioms MicaD40.D_and_A_imply_F_cap
#print axioms MicaD40.comp_pos_D_breaks_cap
#print axioms MicaD40.log_rate_exceeds_power_cap
#print axioms Align41.exactCross
#print axioms Fiber41.bandUnit
#print axioms Fiber41.vanish
#print axioms Fiber41.fiber
#print axioms Fiber41.noShared
#print axioms Arc41.phase
#print axioms Arc41.support
#print axioms Arc41.mass
#print axioms MicaD41.block_alignment_exact_split
#print axioms MicaD41.mask40_crossing_exceeds_budget
#print axioms MicaD41.lt_two_pow
#print axioms MicaD41.diagonal_linear_cannot_cover_exponential
#print axioms MicaD41.negative_shift_det_nonzero
#print axioms Phase42.geom
#print axioms Phase42.chord
#print axioms Phase42.small
#print axioms Phase42.symCost
#print axioms Phase42.total
#print axioms MicaD42.block_alignment_iff_mod_lt
#print axioms MicaD42.principal_plus_harmonic_split
#print axioms MicaD42.kernel_l1_bound_from_max_mode
#print axioms MicaD42.flat_units_zero_high_cond
#print axioms Phase42.energy
#print axioms Phase42.same
#print axioms Phase42.expansion
#print axioms Phase42.diagonal
#print axioms Phase42.retain
#print axioms Phase42.actual
#print axioms Phase42.budget
#print axioms Phase42.halfChar
#print axioms Phase42.flip
#print axioms Phase42.top
