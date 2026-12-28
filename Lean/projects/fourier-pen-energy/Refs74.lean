import Capacity60
import Prime60
import Four60
import Hit60
import Change60
import Hit61
import Ledger61
import Budget61
import Moves61
import AddressAudit60
import Completion61
import Control61
import D60Address
import D61Combined
import D61Audit
import Alias61
import Mask61
import Range61
import Support61
import Vote61
import PanelOrbit
import SeifertPen
import Tick
import Energy
import LissajousGCD
import Centers
import Across
import IntegerCrossings
import EnergyDoubling
import ClockHalf
import ShellSeed
import Weighted
import Actual
import Joint
import RamanujanShells
import Family
import Wheel
import Blind
import Magnitude
import DC

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Capacity60.seven, ``Capacity60.totals, ``Capacity60.bill, ``Capacity60.shortfall, ``Prime60.lessTwice, ``Prime60.prime_isolated, ``Prime60.clock_lower, ``Prime60.narrow, ``Prime60.wilson_pair_excluded, ``Four60.four, ``Four60.totals, ``Four60.bill, ``Four60.negative_prime, ``Four60.zero_only, ``Four60.no_disjoint, ``Hit60.meets, ``Hit60.turn, ``Hit60.opposite, ``Change60.insert_one, ``Change60.change, ``Change60.joint, ``Hit61.meets, ``Hit61.turn, ``Hit61.opposite, ``Ledger61.account, ``Ledger61.shifted, ``Ledger61.ledger, ``Ledger61.pooled_floor, ``Ledger61.zero_iff, ``Budget61.width, ``Budget61.local_cost, ``Budget61.total, ``Moves61.one, ``Moves61.no_reuse, ``Audit60.counter_members, ``Audit60.counter_parts, ``Audit60.counter_sharedPairs, ``Audit60.counter_otherOddPairs, ``Audit60.counter_no_disjoint_cross_class, ``Audit60.counter_exactLoss_contribution, ``Audit60.reuse_arithmetic, ``Audit60.same_clock_address, ``Completion61.complete, ``Completion61.zero, ``Completion61.blind, ``Control61.flat, ``Control61.completion_cost, ``D60Address.endpoint_vs_signedPairs, ``D60Address.pairSplit_exact, ``D60Address.witness_3334_row35_clock6, ``D60Address.same_address_bounded_by_wheel_sq, ``D60Address.no_same_address_collisions_above_2Wsq, ``D61Combined.cross_after_opp_deletion, ``D61Combined.pooled_nondecreasing_under_opp_deletion, ``D61Combined.separated_ge_pooled_after_opp_deletion, ``D61Combined.dft_sum_eq_zero_of_w0_zero, ``D61Combined.wilson_zero_freq_exceptional_identity, ``D61Audit.cross_after_opp_deletion, ``D61Audit.pooled_nondecreasing_under_opp_deletion, ``D61Audit.separated_ge_pooled_after_opp_deletion, ``D61Audit.dft_sum_eq_zero_of_w0_zero, ``D61Audit.wilson_zero_freq_exceptional_identity, ``oddSupportAlias, ``signBlindError, ``Mask61.shifts_hide, ``Mask61.recover, ``Mask61.anchored, ``Mask61.shifted_view, ``Range61.anchored_by_range, ``Support61.supported_test, ``Support61.iff_blind, ``Support61.centered, ``Vote61.random_control, ``PanelOrbit.returns_iff, ``PanelOrbit.first_return, ``PanelOrbit.gearbox, ``SeifertPen.hopf_equal_time_coincidence_constructive, ``SeifertPen.opposite_phase_unequal_weight_nonzero, ``SeifertPen.opposite_coeff_cancels_iff_equal_phase, ``SeifertPen.panel_a2_side_sum_even_a, ``SeifertPen.panel_a2_counterexample_1_3_vs_2_3, ``SeifertPen.disjoint_opp_matching_unmatched_lower_bound, ``Tick.zero_iff, ``Tick.no_tick, ``Tick.power, ``Tick.vanish, ``Tick.pair_vanish, ``Tick.mean_energy, ``LissajousGCD.gcd_sum_diff_bounds, ``LissajousGCD.gcd_sum_diff_dichotomy, ``LissajousGCD.shell26_presets_exact, ``LissajousGCD.no_integer_three_pen_zero_of_not_three_dvd_Q, ``LissajousGCD.three_pen_zero_iff_equal_weights, ``Centers.zero_iff, ``Centers.outer_iff, ``Centers.odd_index, ``Centers.coherent, ``Centers.sum_crossings, ``Centers.across, ``Centers.q26, ``IntegerCrossings.no_integer_opposite_hopf_of_odd_Q, ``IntegerCrossings.no_integer_opposite_hopf_of_t2_zero, ``IntegerCrossings.exact_witnesses_Q26_and_Q6, ``IntegerCrossings.Q6_crossing_times_divisible_by_3, ``IntegerCrossings.flank_cancel_iff_equal_weights, ``IntegerCrossings.odd_comb_center_survives_flank_cancel, ``IntegerCrossings.hopf_z_sum_nonzero_of_non_equatorial, ``EnergyDoubling.exact_half_integer_energy_doubling, ``EnergyDoubling.exact_half_integer_phasor_negation, ``EnergyDoubling.weightedDefect_eq, ``EnergyDoubling.weighted_exact_solutions, ``EnergyDoubling.opposite_center_mobius_counterexample, ``EnergyDoubling.degree_scaling_obstruction, ``EnergyDoubling.integer_s_counterexamples, ``actual_half_tick, ``ShellSeed.at_one, ``Shell.s1_1, ``Shell.s1_5, ``Shell.s5_1, ``Shell.s5_5, ``Shell.s7_1, ``Shell.s7_5, ``Shell.s11_1, ``Shell.s11_5, ``Shell.mean_cross, ``Shell.mu_six, ``Shell.mu_four, ``Shell.both_signs, ``Shell.remaining, ``Shell.exact_examples, ``Shell.contrast, ``RamanujanShells.exact_cross_law_real, ``RamanujanShells.exact_cross_law_complex, ``RamanujanShells.u12_partition_and_squares, ``RamanujanShells.farey_row_complementary_sum, ``RamanujanShells.u12_uniform_clock_cancel_odd, ``RamanujanShells.u12_uniform_clock_equal_even, ``Family.fiveSite, ``Family.familySum, ``Family.no_reuse, ``Wheel.kernel, ``Wheel.signed, ``Blind.invisible, ``Blind.visible, ``Blind.supportSwap, ``Magnitude.parity, ``Magnitude.pairedLoss, ``Fibre.sum_zero, ``Fibre.same_projection, ``Fibre.same_iff, ``Fibre.anchor, ``Fibre.aggregate, ``Fibre.parityAnchor] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Audit60", "Blind", "Budget61", "Capacity60", "Centers", "Change60", "Completion61", "Control61", "D60Address", "D61Audit", "D61Combined", "EnergyDoubling", "Family", "Fibre", "Four60", "FourierHelix", "Hit60", "Hit61", "IntegerCrossings", "Ledger61", "LissajousGCD", "Magnitude", "Mask61", "Moves61", "PanelOrbit", "Prime60", "RamanujanShells", "Range61", "SeifertPen", "Shell", "ShellSeed", "Support61", "Tick", "Vote61", "Wheel", "Wilson59", "WindCap", "actual_half_tick", "oddSupportAlias", "signBlindError"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Capacity60.seven
#print axioms Capacity60.totals
#print axioms Capacity60.bill
#print axioms Capacity60.shortfall
#print axioms Prime60.lessTwice
#print axioms Prime60.prime_isolated
#print axioms Prime60.clock_lower
#print axioms Prime60.narrow
#print axioms Prime60.wilson_pair_excluded
#print axioms Four60.four
#print axioms Four60.totals
#print axioms Four60.bill
#print axioms Four60.negative_prime
#print axioms Four60.zero_only
#print axioms Four60.no_disjoint
#print axioms Hit60.meets
#print axioms Hit60.turn
#print axioms Hit60.opposite
#print axioms Change60.insert_one
#print axioms Change60.change
#print axioms Change60.joint
#print axioms Hit61.meets
#print axioms Hit61.turn
#print axioms Hit61.opposite
#print axioms Ledger61.account
#print axioms Ledger61.shifted
#print axioms Ledger61.ledger
#print axioms Ledger61.pooled_floor
#print axioms Ledger61.zero_iff
#print axioms Budget61.width
#print axioms Budget61.local_cost
#print axioms Budget61.total
#print axioms Moves61.one
#print axioms Moves61.no_reuse
#print axioms Audit60.counter_members
#print axioms Audit60.counter_parts
#print axioms Audit60.counter_sharedPairs
#print axioms Audit60.counter_otherOddPairs
#print axioms Audit60.counter_no_disjoint_cross_class
#print axioms Audit60.counter_exactLoss_contribution
#print axioms Audit60.reuse_arithmetic
#print axioms Audit60.same_clock_address
#print axioms Completion61.complete
#print axioms Completion61.zero
#print axioms Completion61.blind
#print axioms Control61.flat
#print axioms Control61.completion_cost
#print axioms D60Address.endpoint_vs_signedPairs
#print axioms D60Address.pairSplit_exact
#print axioms D60Address.witness_3334_row35_clock6
#print axioms D60Address.same_address_bounded_by_wheel_sq
#print axioms D60Address.no_same_address_collisions_above_2Wsq
#print axioms D61Combined.cross_after_opp_deletion
#print axioms D61Combined.pooled_nondecreasing_under_opp_deletion
#print axioms D61Combined.separated_ge_pooled_after_opp_deletion
#print axioms D61Combined.dft_sum_eq_zero_of_w0_zero
#print axioms D61Combined.wilson_zero_freq_exceptional_identity
#print axioms D61Audit.cross_after_opp_deletion
#print axioms D61Audit.pooled_nondecreasing_under_opp_deletion
#print axioms D61Audit.separated_ge_pooled_after_opp_deletion
#print axioms D61Audit.dft_sum_eq_zero_of_w0_zero
#print axioms D61Audit.wilson_zero_freq_exceptional_identity
#print axioms oddSupportAlias
#print axioms signBlindError
#print axioms Mask61.shifts_hide
#print axioms Mask61.recover
#print axioms Mask61.anchored
#print axioms Mask61.shifted_view
#print axioms Range61.anchored_by_range
#print axioms Support61.supported_test
#print axioms Support61.iff_blind
#print axioms Support61.centered
#print axioms Vote61.random_control
#print axioms PanelOrbit.returns_iff
#print axioms PanelOrbit.first_return
#print axioms PanelOrbit.gearbox
#print axioms SeifertPen.hopf_equal_time_coincidence_constructive
#print axioms SeifertPen.opposite_phase_unequal_weight_nonzero
#print axioms SeifertPen.opposite_coeff_cancels_iff_equal_phase
#print axioms SeifertPen.panel_a2_side_sum_even_a
#print axioms SeifertPen.panel_a2_counterexample_1_3_vs_2_3
#print axioms SeifertPen.disjoint_opp_matching_unmatched_lower_bound
#print axioms Tick.zero_iff
#print axioms Tick.no_tick
#print axioms Tick.power
#print axioms Tick.vanish
#print axioms Tick.pair_vanish
#print axioms Tick.mean_energy
#print axioms LissajousGCD.gcd_sum_diff_bounds
#print axioms LissajousGCD.gcd_sum_diff_dichotomy
#print axioms LissajousGCD.shell26_presets_exact
#print axioms LissajousGCD.no_integer_three_pen_zero_of_not_three_dvd_Q
#print axioms LissajousGCD.three_pen_zero_iff_equal_weights
#print axioms Centers.zero_iff
#print axioms Centers.outer_iff
#print axioms Centers.odd_index
#print axioms Centers.coherent
#print axioms Centers.sum_crossings
#print axioms Centers.across
#print axioms Centers.q26
#print axioms IntegerCrossings.no_integer_opposite_hopf_of_odd_Q
#print axioms IntegerCrossings.no_integer_opposite_hopf_of_t2_zero
#print axioms IntegerCrossings.exact_witnesses_Q26_and_Q6
#print axioms IntegerCrossings.Q6_crossing_times_divisible_by_3
#print axioms IntegerCrossings.flank_cancel_iff_equal_weights
#print axioms IntegerCrossings.odd_comb_center_survives_flank_cancel
#print axioms IntegerCrossings.hopf_z_sum_nonzero_of_non_equatorial
#print axioms EnergyDoubling.exact_half_integer_energy_doubling
#print axioms EnergyDoubling.exact_half_integer_phasor_negation
#print axioms EnergyDoubling.weightedDefect_eq
#print axioms EnergyDoubling.weighted_exact_solutions
#print axioms EnergyDoubling.opposite_center_mobius_counterexample
#print axioms EnergyDoubling.degree_scaling_obstruction
#print axioms EnergyDoubling.integer_s_counterexamples
#print axioms actual_half_tick
#print axioms ShellSeed.at_one
#print axioms Shell.s1_1
#print axioms Shell.s1_5
#print axioms Shell.s5_1
#print axioms Shell.s5_5
#print axioms Shell.s7_1
#print axioms Shell.s7_5
#print axioms Shell.s11_1
#print axioms Shell.s11_5
#print axioms Shell.mean_cross
#print axioms Shell.mu_six
#print axioms Shell.mu_four
#print axioms Shell.both_signs
#print axioms Shell.remaining
#print axioms Shell.exact_examples
#print axioms Shell.contrast
#print axioms RamanujanShells.exact_cross_law_real
#print axioms RamanujanShells.exact_cross_law_complex
#print axioms RamanujanShells.u12_partition_and_squares
#print axioms RamanujanShells.farey_row_complementary_sum
#print axioms RamanujanShells.u12_uniform_clock_cancel_odd
#print axioms RamanujanShells.u12_uniform_clock_equal_even
#print axioms Family.fiveSite
#print axioms Family.familySum
#print axioms Family.no_reuse
#print axioms Wheel.kernel
#print axioms Wheel.signed
#print axioms Blind.invisible
#print axioms Blind.visible
#print axioms Blind.supportSwap
#print axioms Magnitude.parity
#print axioms Magnitude.pairedLoss
#print axioms Fibre.sum_zero
#print axioms Fibre.same_projection
#print axioms Fibre.same_iff
#print axioms Fibre.anchor
#print axioms Fibre.aggregate
#print axioms Fibre.parityAnchor
