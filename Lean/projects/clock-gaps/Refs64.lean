import Locked
import Growth
import Exchange
import Clock3Survivors
import Isolate
import Dyadic
import Dyadic27
import SmallGcdObstruction
import Sparse
import Gaps
import Anchor
import TypeOne
import Gaps28
import Clock2Residual
import Tail
import Mixed
open Lean
run_cmd do
  let env ← getEnv
  for k in [``Locked.rigid, ``Locked.band, ``Locked.rowCost, ``Locked.isolated, ``Locked.unavoidable, ``Locked.primeBand, ``Locked.abundant, ``Locked.choose_bound, ``Locked.ninth, ``Locked.noUniform, ``Exchange.reinforce, ``Exchange.offset, ``Exchange.noExchange, ``Exchange.obstruction, ``MicaSurvivors.energy_change_eq, ``MicaSurvivors.strict_offset_iff, ``MicaSurvivors.reinforcement_increases_energy, ``MicaSurvivors.overshoot_fails_offset, ``MicaSurvivors.strict_overshoot_increases_energy, ``MicaSurvivors.greedy_unmatched_ge_signed, ``MicaSurvivors.clock3_ratio_lt_five, ``MicaSurvivors.no_prime_divides_semiprime_in_clock3, ``MicaSurvivors.legal_exchange_preserves_sum, ``MicaSurvivors.matching_unmatched_ge_signed, ``MicaSurvivors.weighted_unmatched_mass_ge_signed_floor, ``MicaSurvivors.witnesses_q1_q2, ``Isolate.adjacent, ``Isolate.separation, ``Isolate.mass, ``Isolate.necessary, ``Isolate.floorBound, ``ClockGrid.packing, ``ClockGrid.tail, ``ClockGrid.expand, ``ClockGrid.reduction, ``ClockGrid.clockWidth, ``ClockGrid.gridWidth, ``ClockGrid.strip, ``ClockGrid.signedReduction, ``MicaDyadic27.sq_nonneg_int, ``MicaDyadic27.cauchy_schwarz_blocks, ``MicaDyadic27.dyadic_block_quasi_rh_obstruction, ``MicaDyadic27.odd_shift_sibling_vanishes, ``MicaDyadic27.cross_layer_gap_eq, ``MicaDyadic27.cross_layer_le_unsigned, ``MicaDyadic27.singleton_isolate_no_cancel, ``MicaDyadic27.same_parity_isolate_no_cancel, ``MicaDyadic27.mixed_parity_strict_cancel, ``MicaDyadic27.weighted_signed_le_unsigned, ``MicaSmallGcd27.sq_nonneg_int, ``MicaSmallGcd27.sumSqInt_nonneg, ``MicaSmallGcd27.cauchy_schwarz_blocks, ``MicaSmallGcd27.one_sided_small_gcd_forces_mertens_bound, ``MicaSmallGcd27.unconditional_small_gcd_lower_bound, ``MicaSmallGcd27.gcd_not_dvd_two_three, ``MicaSmallGcd27.no_mid_gcd_below_five, ``MicaSmallGcd27.no_coprime6_gcd_gt1_in_block8, ``ClockGrid.exceptionPacking, ``ClockGrid.sparse, ``ClockGrid.afterExceptions, ``ClockGrid.priceBound, ``ClockGrid.sparseGrid, ``ClockGrid.typicalUpper, ``ClockGrid.noThree, ``ClockGrid.exactLayer, ``ClockGrid.automatic, ``ClockGrid.residualFilter, ``Anchor.certify, ``Anchor.isolatedCancellation, ``TypeOne.unit, ``TypeOne.sieve, ``TypeOne.centered, ``TypeOne.centeredEnergy, ``MicaGaps28.smooth_isolation_threshold, ``MicaGaps28.occupation_one_no_cancel, ``MicaGaps28.occupation_two_mixed_vanishes, ``MicaGaps28.rescaling_gcd_iff, ``MicaGaps28.rescaling_gap_eq, ``MicaGaps28.hall_cut_positive_iff, ``MicaGaps28.vaughan_block_energy_split, ``MicaGaps28.vaughan_list_energy_split, ``MicaClock2.six_x_bounds, ``MicaClock2.clock_ge_two, ``MicaClock2.above_sqrt_two_thirds_clock_eq_two, ``MicaClock2.common_row_bound, ``MicaClock2.common_row_clock_eq_two_K, ``MicaClock2.common_row_clock_eq_two_H, ``MicaClock2.clock_eq_three_criterion, ``MicaClock2.migration_2_to_3, ``MicaClock2.common_delta_annihilation, ``MicaClock2.sumSq_append, ``MicaClock2.sumSq_replicate, ``MicaClock2.energy_split_common_sub, ``MicaClock2.six_mul_sumSqNat, ``MicaClock2.arrival_cubic_lower_bound, ``MicaClock2.positive_uniform_row_lower_bound, ``MicaClock2.concrete_migration_19_20, ``ClockStrip.two, ``ClockStrip.flat, ``ClockStrip.retained, ``ClockStrip.three, ``ClockStrip.remains, ``ClockStrip.concentration, ``ClockStrip.span, ``ClockStrip.highClock, ``Mixed.identityV, ``Mixed.point, ``Mixed.forcedDiag, ``Mixed.diagV, ``Mixed.affine, ``Mixed.total, ``Mixed.offZero, ``Mixed.sameMixed, ``Mixed.doubleCorr, ``Mixed.oddCut, ``Mixed.direction, ``Mixed.equalCutDirection, ``Mixed.truncSum, ``Mixed.cut_is_first, ``Mixed.shape, ``Mixed.indistinguishable] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Anchor", "ClockGrid", "ClockStrip", "Exchange", "Isolate", "Locked", "MicaClock2", "MicaDyadic27", "MicaGaps28", "MicaSmallGcd27", "MicaSurvivors", "Mixed", "TypeOne"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"


#print axioms Locked.rigid
#print axioms Locked.band
#print axioms Locked.rowCost
#print axioms Locked.isolated
#print axioms Locked.unavoidable
#print axioms Locked.primeBand
#print axioms Locked.abundant
#print axioms Locked.choose_bound
#print axioms Locked.ninth
#print axioms Locked.noUniform
#print axioms Exchange.reinforce
#print axioms Exchange.offset
#print axioms Exchange.noExchange
#print axioms Exchange.obstruction
#print axioms MicaSurvivors.energy_change_eq
#print axioms MicaSurvivors.strict_offset_iff
#print axioms MicaSurvivors.reinforcement_increases_energy
#print axioms MicaSurvivors.overshoot_fails_offset
#print axioms MicaSurvivors.strict_overshoot_increases_energy
#print axioms MicaSurvivors.greedy_unmatched_ge_signed
#print axioms MicaSurvivors.clock3_ratio_lt_five
#print axioms MicaSurvivors.no_prime_divides_semiprime_in_clock3
#print axioms MicaSurvivors.legal_exchange_preserves_sum
#print axioms MicaSurvivors.matching_unmatched_ge_signed
#print axioms MicaSurvivors.weighted_unmatched_mass_ge_signed_floor
#print axioms MicaSurvivors.witnesses_q1_q2
#print axioms Isolate.adjacent
#print axioms Isolate.separation
#print axioms Isolate.mass
#print axioms Isolate.necessary
#print axioms Isolate.floorBound
#print axioms ClockGrid.packing
#print axioms ClockGrid.tail
#print axioms ClockGrid.expand
#print axioms ClockGrid.reduction
#print axioms ClockGrid.clockWidth
#print axioms ClockGrid.gridWidth
#print axioms ClockGrid.strip
#print axioms ClockGrid.signedReduction
#print axioms MicaDyadic27.sq_nonneg_int
#print axioms MicaDyadic27.cauchy_schwarz_blocks
#print axioms MicaDyadic27.dyadic_block_quasi_rh_obstruction
#print axioms MicaDyadic27.odd_shift_sibling_vanishes
#print axioms MicaDyadic27.cross_layer_gap_eq
#print axioms MicaDyadic27.cross_layer_le_unsigned
#print axioms MicaDyadic27.singleton_isolate_no_cancel
#print axioms MicaDyadic27.same_parity_isolate_no_cancel
#print axioms MicaDyadic27.mixed_parity_strict_cancel
#print axioms MicaDyadic27.weighted_signed_le_unsigned
#print axioms MicaSmallGcd27.sq_nonneg_int
#print axioms MicaSmallGcd27.sumSqInt_nonneg
#print axioms MicaSmallGcd27.cauchy_schwarz_blocks
#print axioms MicaSmallGcd27.one_sided_small_gcd_forces_mertens_bound
#print axioms MicaSmallGcd27.unconditional_small_gcd_lower_bound
#print axioms MicaSmallGcd27.gcd_not_dvd_two_three
#print axioms MicaSmallGcd27.no_mid_gcd_below_five
#print axioms MicaSmallGcd27.no_coprime6_gcd_gt1_in_block8
#print axioms ClockGrid.exceptionPacking
#print axioms ClockGrid.sparse
#print axioms ClockGrid.afterExceptions
#print axioms ClockGrid.priceBound
#print axioms ClockGrid.sparseGrid
#print axioms ClockGrid.typicalUpper
#print axioms ClockGrid.noThree
#print axioms ClockGrid.exactLayer
#print axioms ClockGrid.automatic
#print axioms ClockGrid.residualFilter
#print axioms Anchor.certify
#print axioms Anchor.isolatedCancellation
#print axioms TypeOne.unit
#print axioms TypeOne.sieve
#print axioms TypeOne.centered
#print axioms TypeOne.centeredEnergy
#print axioms MicaGaps28.smooth_isolation_threshold
#print axioms MicaGaps28.occupation_one_no_cancel
#print axioms MicaGaps28.occupation_two_mixed_vanishes
#print axioms MicaGaps28.rescaling_gcd_iff
#print axioms MicaGaps28.rescaling_gap_eq
#print axioms MicaGaps28.hall_cut_positive_iff
#print axioms MicaGaps28.vaughan_block_energy_split
#print axioms MicaGaps28.vaughan_list_energy_split
#print axioms MicaClock2.six_x_bounds
#print axioms MicaClock2.clock_ge_two
#print axioms MicaClock2.above_sqrt_two_thirds_clock_eq_two
#print axioms MicaClock2.common_row_bound
#print axioms MicaClock2.common_row_clock_eq_two_K
#print axioms MicaClock2.common_row_clock_eq_two_H
#print axioms MicaClock2.clock_eq_three_criterion
#print axioms MicaClock2.migration_2_to_3
#print axioms MicaClock2.common_delta_annihilation
#print axioms MicaClock2.sumSq_append
#print axioms MicaClock2.sumSq_replicate
#print axioms MicaClock2.energy_split_common_sub
#print axioms MicaClock2.six_mul_sumSqNat
#print axioms MicaClock2.arrival_cubic_lower_bound
#print axioms MicaClock2.positive_uniform_row_lower_bound
#print axioms MicaClock2.concrete_migration_19_20
#print axioms ClockStrip.two
#print axioms ClockStrip.flat
#print axioms ClockStrip.retained
#print axioms ClockStrip.three
#print axioms ClockStrip.remains
#print axioms ClockStrip.concentration
#print axioms ClockStrip.span
#print axioms ClockStrip.highClock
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
