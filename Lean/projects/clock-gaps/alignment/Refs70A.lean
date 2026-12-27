import D45.Core
import Gain45
import Cube45
import Local45
import Ten45
import Sharp45
import Receipts45
import FirstDiff46
import SecondPass46
import Regime47
import Occ48

open Lean
run_cmd do
  let env ← getEnv
  for k in [``MicaD45.windowEnergy_cast, ``MicaD45.offPairs_eq_rect_off, ``MicaD45.sq_sum_eq_diag_add_ordered_pairs, ``MicaD45.product_sum_expansion, ``MicaD45.four_corner_energy_expansion, ``MicaD45.four_corner_product_expansion, ``MicaD45.sum_even_add_sum_odd, ``MicaD45.sq_sum_even_add_odd, ``MicaD45.sum_mod_three_decomp, ``MicaD45.sq_sum_mod_three, ``MicaD45.verticalSupport_eq_filter_three, ``MicaD45.sum_verticalSupport_eq_three_div, ``MicaD45.three_dvd_four_corner_product, ``MicaD45.mod3Gate_four_corner_product_eq_zero, ``MicaD45.even_of_odd_four_corners, ``MicaD45.oddGate_four_corner_product_eq_zero_of_not_even, ``MicaD45.windowEnergy_le_card_mul_bound, ``MicaD45.range_windowEnergy_le, ``MicaD45.sq_sum_le_card_mul_windowEnergy, ``MicaD45.abs_sum_le_card_of_abs_le_one, ``MicaD45.natAbs_le_of_abs_le_natCast, ``MicaD45.pairWeight_sq_le_one, ``MicaD45.abs_pairWeight_le_one, ``MicaD45.natAbs_sum_pairWeight_le_card, ``MicaD45.sum_pairWeight_sq_le_card, ``MicaD45.windowEnergy_pairWeight_le, ``MicaD45.two_mul_le_sq_add_sq, ``MicaD45.offPairs_eq_zero_of_mul_eq_zero, ``MicaD45.sq_sum_eq_diag_of_mul_eq_zero, ``MicaD45.windowEnergy_exception_cap, ``MicaD45.eight_mul_floor_window, ``MicaD45.scaled_energy_bound_of_card_bound, ``MicaD45.scaled_energy_bound_at_floor, ``MicaD45.scaled_windowEnergy_bound_at_floor, ``MicaD45.scaled_pairWeight_windowEnergy_bound_at_floor, ``Gain45.band_size, ``Gain45.diagonal, ``Gain45.near_budget, ``Cube45.distinct, ``Cube45.orth, ``Cube45.averaged, ``Cube45.split_change, ``Cube45.periodic_pair, ``Cube45.periodic_step, ``Cube45.rowSplit, ``Cube45.orbitEnergy, ``Local45.localChoice, ``Local45.joint, ``Ten45.third_size, ``Ten45.tripleCount, ``Ten45.ten, ``Sharp45.explicitTen, ``Receipts45.layer100g1, ``Receipts45.layer100g5, ``Receipts45.layer100g7, ``Receipts45.layer196g1, ``Receipts45.layer196g5, ``Receipts45.layer196g7, ``Receipts45.layer196g11, ``Receipts45.layer196g13, ``Receipts45.dir100p3, ``Receipts45.dir100p5, ``Receipts45.dir100p7, ``Receipts45.dir100p11, ``Receipts45.dir100p13, ``Receipts45.dir100p17, ``Receipts45.dir100p19, ``Receipts45.dir196p3, ``Receipts45.dir196p5, ``Receipts45.dir196p7, ``Receipts45.dir196p11, ``Receipts45.dir196p13, ``Receipts45.dir196p17, ``Receipts45.dir196p19, ``Receipts45.prefixMoves, ``FirstDiff46.diffSet_symm, ``FirstDiff46.firstDiff_symm, ``FirstDiff46.diffSet_nonempty, ``FirstDiff46.firstDiff_mem, ``FirstDiff46.firstDiff_le, ``FirstDiff46.firstDiff_prime_ge_five, ``FirstDiff46.firstDiff_not_dvd_L, ``FirstDiff46.firstDiff_partition_eq_off, ``FirstDiff46.energy_eq_card_add_sum_sliceR, ``FirstDiff46.large_firstDiff_positive, ``FirstDiff46.large_sliceR_nonneg, ``SecondPass46.restrictedSwap_mem, ``SecondPass46.restrictedSwap_invol, ``SecondPass46.restrictedSwap_exact_cancel, ``SecondPass46.same_strip_ratio_obstruction, ``SecondPass46.two_pass_disjoint_cancel, ``Regime47.regime_partition, ``Regime47.energy_eq_diag_add_SMT, ``Regime47.inter_eq_iff_firstDiff_not_mem, ``Regime47.classEnergy_eq_card_add_complement, ``Regime47.medium_plus_tail_eq_smallClassEnergy, ``Regime47.tail_eq_unsigned_collisions, ``Regime47.medium_plus_tail_ge_neg_card, ``Regime47.sign_uniform_no_cancel, ``Occ48.small_occ_decomp, ``Occ48.add_z1_reduces_iff, ``Occ48.y_sq_le_smallClassEnergy, ``Occ48.m0_monochromatic, ``Occ48.medium_parity_flip, ``Occ48.medium_occ_cascade] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Actual", "Cube45", "FilteredPrefixInvolution", "FirstDiff46", "Gain45", "Local45", "MicaD44", "MicaD45", "Occ48", "Phase42", "Receipts45", "Rect43", "Regime47", "SecondPass46", "Sharp45", "Shift44", "Ten45"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms MicaD45.windowEnergy_cast
#print axioms MicaD45.offPairs_eq_rect_off
#print axioms MicaD45.sq_sum_eq_diag_add_ordered_pairs
#print axioms MicaD45.product_sum_expansion
#print axioms MicaD45.four_corner_energy_expansion
#print axioms MicaD45.four_corner_product_expansion
#print axioms MicaD45.sum_even_add_sum_odd
#print axioms MicaD45.sq_sum_even_add_odd
#print axioms MicaD45.sum_mod_three_decomp
#print axioms MicaD45.sq_sum_mod_three
#print axioms MicaD45.verticalSupport_eq_filter_three
#print axioms MicaD45.sum_verticalSupport_eq_three_div
#print axioms MicaD45.three_dvd_four_corner_product
#print axioms MicaD45.mod3Gate_four_corner_product_eq_zero
#print axioms MicaD45.even_of_odd_four_corners
#print axioms MicaD45.oddGate_four_corner_product_eq_zero_of_not_even
#print axioms MicaD45.windowEnergy_le_card_mul_bound
#print axioms MicaD45.range_windowEnergy_le
#print axioms MicaD45.sq_sum_le_card_mul_windowEnergy
#print axioms MicaD45.abs_sum_le_card_of_abs_le_one
#print axioms MicaD45.natAbs_le_of_abs_le_natCast
#print axioms MicaD45.pairWeight_sq_le_one
#print axioms MicaD45.abs_pairWeight_le_one
#print axioms MicaD45.natAbs_sum_pairWeight_le_card
#print axioms MicaD45.sum_pairWeight_sq_le_card
#print axioms MicaD45.windowEnergy_pairWeight_le
#print axioms MicaD45.two_mul_le_sq_add_sq
#print axioms MicaD45.offPairs_eq_zero_of_mul_eq_zero
#print axioms MicaD45.sq_sum_eq_diag_of_mul_eq_zero
#print axioms MicaD45.windowEnergy_exception_cap
#print axioms MicaD45.eight_mul_floor_window
#print axioms MicaD45.scaled_energy_bound_of_card_bound
#print axioms MicaD45.scaled_energy_bound_at_floor
#print axioms MicaD45.scaled_windowEnergy_bound_at_floor
#print axioms MicaD45.scaled_pairWeight_windowEnergy_bound_at_floor
#print axioms Gain45.band_size
#print axioms Gain45.diagonal
#print axioms Gain45.near_budget
#print axioms Cube45.distinct
#print axioms Cube45.orth
#print axioms Cube45.averaged
#print axioms Cube45.split_change
#print axioms Cube45.periodic_pair
#print axioms Cube45.periodic_step
#print axioms Cube45.rowSplit
#print axioms Cube45.orbitEnergy
#print axioms Local45.localChoice
#print axioms Local45.joint
#print axioms Ten45.third_size
#print axioms Ten45.tripleCount
#print axioms Ten45.ten
#print axioms Sharp45.explicitTen
#print axioms Receipts45.layer100g1
#print axioms Receipts45.layer100g5
#print axioms Receipts45.layer100g7
#print axioms Receipts45.layer196g1
#print axioms Receipts45.layer196g5
#print axioms Receipts45.layer196g7
#print axioms Receipts45.layer196g11
#print axioms Receipts45.layer196g13
#print axioms Receipts45.dir100p3
#print axioms Receipts45.dir100p5
#print axioms Receipts45.dir100p7
#print axioms Receipts45.dir100p11
#print axioms Receipts45.dir100p13
#print axioms Receipts45.dir100p17
#print axioms Receipts45.dir100p19
#print axioms Receipts45.dir196p3
#print axioms Receipts45.dir196p5
#print axioms Receipts45.dir196p7
#print axioms Receipts45.dir196p11
#print axioms Receipts45.dir196p13
#print axioms Receipts45.dir196p17
#print axioms Receipts45.dir196p19
#print axioms Receipts45.prefixMoves
#print axioms FirstDiff46.diffSet_symm
#print axioms FirstDiff46.firstDiff_symm
#print axioms FirstDiff46.diffSet_nonempty
#print axioms FirstDiff46.firstDiff_mem
#print axioms FirstDiff46.firstDiff_le
#print axioms FirstDiff46.firstDiff_prime_ge_five
#print axioms FirstDiff46.firstDiff_not_dvd_L
#print axioms FirstDiff46.firstDiff_partition_eq_off
#print axioms FirstDiff46.energy_eq_card_add_sum_sliceR
#print axioms FirstDiff46.large_firstDiff_positive
#print axioms FirstDiff46.large_sliceR_nonneg
#print axioms SecondPass46.restrictedSwap_mem
#print axioms SecondPass46.restrictedSwap_invol
#print axioms SecondPass46.restrictedSwap_exact_cancel
#print axioms SecondPass46.same_strip_ratio_obstruction
#print axioms SecondPass46.two_pass_disjoint_cancel
#print axioms Regime47.regime_partition
#print axioms Regime47.energy_eq_diag_add_SMT
#print axioms Regime47.inter_eq_iff_firstDiff_not_mem
#print axioms Regime47.classEnergy_eq_card_add_complement
#print axioms Regime47.medium_plus_tail_eq_smallClassEnergy
#print axioms Regime47.tail_eq_unsigned_collisions
#print axioms Regime47.medium_plus_tail_ge_neg_card
#print axioms Regime47.sign_uniform_no_cancel
#print axioms Occ48.small_occ_decomp
#print axioms Occ48.add_z1_reduces_iff
#print axioms Occ48.y_sq_le_smallClassEnergy
#print axioms Occ48.m0_monochromatic
#print axioms Occ48.medium_parity_flip
#print axioms Occ48.medium_occ_cascade
