import SurvivorBridge
import CommonFibre50
import WheelRefine51
import D52Combined
import PrimeExit52
import CrossPrime52
import D53Combined
import Count53
import Lock53
import Triple53
import Bridge53
import D54Sectors
import Fixed54
import Blocks54
import Joint54
import Drift55
import Jump55
import D55Dynamics
import Restrict55

open Lean
run_cmd do
  let env ← getEnv
  for k in [``SurvivorBridge.commonLabel, ``SurvivorBridge.sameFibre, ``CommonFibre50.fibreSum_eq_wheel, ``CommonFibre50.wheel_pos, ``CommonFibre50.wheel_squarefree, ``CommonFibre50.mul_div_eq_self, ``CommonFibre50.mem_wheelFibre_props, ``CommonFibre50.fibre_zero_of_not_squarefree, ``CommonFibre50.fibre_zero_of_not_coprime, ``CommonFibre50.fibreSum_eq_Hm, ``CommonFibre50.prime_fibre_eq_neg_one, ``CommonFibre50.within_fibre_cancel_invariance, ``CommonFibre50.cross_fibre_q_bound, ``WheelRefine51.non_squarefree_core_not_coprime, ``WheelRefine51.intermediate_wheel_ne_factorial, ``WheelRefine51.mem_fibreW_props, ``WheelRefine51.fibreW_empty_of_not_mem_coreSet, ``WheelRefine51.H_W_eq_zero_of_not_mem_coreSet, ``WheelRefine51.H_W_eq_mu_mul_S_W, ``WheelRefine51.V_band_eq_sum_H_W, ``WheelRefine51.abs_V_band_le_A_mass, ``WheelRefine51.gcd_mul_prime_of_not_dvd, ``WheelRefine51.gcd_mul_prime_of_dvd, ``WheelRefine51.fibreW_mul_prime_disjoint, ``WheelRefine51.fibreW_mul_prime_union, ``WheelRefine51.H_W_mul_prime_add, ``WheelRefine51.pairGain_eq_two_min, ``WheelRefine51.pairGain_nonneg, ``WheelRefine51.mergeGain_nonneg, ``WheelRefine51.sum_coreSet_split, ``WheelRefine51.A_mass_step_eq, ``WheelRefine51.A_mass_step_le, ``WheelRefine51.A_mass_telescope, ``WheelRefine51.A_mass_comm, ``WheelRefine51.two_step_gain_comm, ``WheelRefine51.prime_fibreW_eq_neg_one, ``WheelRefine51.A_mass_ge_prime_floor, ``WheelRefine51.moebius_mul_self_of_squarefree, ``WheelRefine51.abs_moebius_of_squarefree, ``WheelRefine51.sign_test_indep_of_mu, ``WheelRefine51.divisors_35, ``WheelRefine51.moebius_35, ``WheelRefine51.subfamily_A_pairGain_eq_two, ``WheelRefine51.mergeGain_35_29_ge_two_subfamA, ``WheelRefine51.step_gain_order_dependent_57, ``D52Combined.prime_coprime_wheel_of_gt, ``D52Combined.prime_singleton_floor_wheel_le_half, ``D52Combined.A_mass_ge_P_band_of_le_half, ``D52Combined.V_band_split_rough_comp, ``D52Combined.A_mass_split_rough_comp, ``D52Combined.roughCore_fibre_eq_singleton, ``D52Combined.within_core_vacuous_on_rough, ``D52Combined.roughCore_H_W_eq_moebius, ``D52Combined.A_rough_eq_card, ``D52Combined.roughCore_is_prime_at_sqrt, ``D52Combined.roughCore_eq_neg_one_at_sqrt, ``D52Combined.comp_only_pairing_leaves_rough_floor, ``D52Combined.sq_sum_le_card_mul_sum_sq, ``D52Combined.posPart_sq_le_max_bb2a, ``D52Combined.posPart_cs_lower_bound, ``D52Combined.net_sum_neg_despite_B_ge_two_A, ``PrimeExit52.coprime_exit, ``PrimeExit52.required_exits, ``PrimeExit52.prime_isolated, ``PrimeExit52.survivor_floor, ``PrimeExit52.rough_exact, ``PrimeExit52.unique_supply, ``PrimeExit52.cover_primes, ``D53Combined.DisjointMatching.matched_subset, ``D53Combined.matching_exact_partition, ``D53Combined.matching_preserves_signed_sum, ``D53Combined.abs_sum_le_card_of_abs_le_one, ``D53Combined.unmatched_card_ge_abs_signed_sum, ``D53Combined.combined_wheel_cross_lower_bound, ``D53Combined.combined_wheel_ps_lower_bound, ``D53Combined.band_divisor_moves_empty, ``D53Combined.prefix_divisor_edge_small_endpoint, ``D53Combined.bipartite_hall_cut_bound, ``D53Combined.bipartite_signed_sum_lower_bound, ``D53Combined.prefix_divisor_matching_residual_floor, ``Count53.plus, ``Count53.minus, ``Lock53.inside, ``Lock53.lift_sign, ``Lock53.preserves, ``Lock53.survivor, ``Lock53.floor_bound, ``Lock53.growing_wheel, ``Triple53.locked, ``Triple53.triple, ``Bridge53.combined_obstruction, ``D54Sectors.sum_wheelFibreSum_eq_V, ``D54Sectors.unique_large_prime_divisor, ``D54Sectors.large_prime_cofactor_iff, ``D54Sectors.large_prime_cofactor_moebius, ``D54Sectors.V_eq_Vsmooth_add_Vlarge, ``D54Sectors.V_large_eq_neg_sum_primes, ``D54Sectors.V_eq_Vsmooth_sub_sum_primes, ``D54Sectors.sum_primes_eq_order_grouped, ``D54Sectors.M6_eq_V_add_M6_half, ``D54Sectors.abs_M6_le_sum_dyadic_V, ``Fixed54.witness, ``Fixed54.nonzero, ``Fixed54.coeff_nonzero, ``Blocks54.telesc, ``Blocks54.single, ``Blocks54.exact_coeff, ``Blocks54.no_fixed_balance, ``Joint54.same, ``Joint54.first_groups, ``Joint54.kernel_expansion, ``Joint54.kernel_error, ``Drift55.c_pos, ``Drift55.reg_at, ``Drift55.reg_deriv, ``Drift55.e_one, ``Drift55.den_one, ``Drift55.inv_deriv, ``Drift55.second_coeff, ``Jump55.pred_div, ``Jump55.large_jump, ``Jump55.smooth_jump, ``D55Dynamics.V_eq_S_add_L_at, ``D55Dynamics.centering_sum_eq_V, ``D55Dynamics.centering_abs_lower_bound, ``D55Dynamics.V_eq_sum_bandWeight, ``D55Dynamics.V_step_exact, ``D55Dynamics.V_interval_telescoping, ``D55Dynamics.threshold_shift_exact_opposite, ``D55Dynamics.composite_threshold_zero_migration, ``D55Dynamics.prime_square_migration_exact, ``D55Dynamics.prime_square_migration_cancels, ``Restrict55.prime_factor, ``Restrict55.weight, ``Restrict55.step, ``Restrict55.bridge] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Blocks54", "Bridge53", "CommonFibre50", "Count53", "D52Combined", "D53Combined", "D54Sectors", "D55Dynamics", "Drift55", "Fixed54", "Joint54", "Jump55", "Lock53", "PrimeExit52", "Restrict55", "SurvivorBridge", "Triple53", "WheelRefine51"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms SurvivorBridge.commonLabel
#print axioms SurvivorBridge.sameFibre
#print axioms CommonFibre50.fibreSum_eq_wheel
#print axioms CommonFibre50.wheel_pos
#print axioms CommonFibre50.wheel_squarefree
#print axioms CommonFibre50.mul_div_eq_self
#print axioms CommonFibre50.mem_wheelFibre_props
#print axioms CommonFibre50.fibre_zero_of_not_squarefree
#print axioms CommonFibre50.fibre_zero_of_not_coprime
#print axioms CommonFibre50.fibreSum_eq_Hm
#print axioms CommonFibre50.prime_fibre_eq_neg_one
#print axioms CommonFibre50.within_fibre_cancel_invariance
#print axioms CommonFibre50.cross_fibre_q_bound
#print axioms WheelRefine51.non_squarefree_core_not_coprime
#print axioms WheelRefine51.intermediate_wheel_ne_factorial
#print axioms WheelRefine51.mem_fibreW_props
#print axioms WheelRefine51.fibreW_empty_of_not_mem_coreSet
#print axioms WheelRefine51.H_W_eq_zero_of_not_mem_coreSet
#print axioms WheelRefine51.H_W_eq_mu_mul_S_W
#print axioms WheelRefine51.V_band_eq_sum_H_W
#print axioms WheelRefine51.abs_V_band_le_A_mass
#print axioms WheelRefine51.gcd_mul_prime_of_not_dvd
#print axioms WheelRefine51.gcd_mul_prime_of_dvd
#print axioms WheelRefine51.fibreW_mul_prime_disjoint
#print axioms WheelRefine51.fibreW_mul_prime_union
#print axioms WheelRefine51.H_W_mul_prime_add
#print axioms WheelRefine51.pairGain_eq_two_min
#print axioms WheelRefine51.pairGain_nonneg
#print axioms WheelRefine51.mergeGain_nonneg
#print axioms WheelRefine51.sum_coreSet_split
#print axioms WheelRefine51.A_mass_step_eq
#print axioms WheelRefine51.A_mass_step_le
#print axioms WheelRefine51.A_mass_telescope
#print axioms WheelRefine51.A_mass_comm
#print axioms WheelRefine51.two_step_gain_comm
#print axioms WheelRefine51.prime_fibreW_eq_neg_one
#print axioms WheelRefine51.A_mass_ge_prime_floor
#print axioms WheelRefine51.moebius_mul_self_of_squarefree
#print axioms WheelRefine51.abs_moebius_of_squarefree
#print axioms WheelRefine51.sign_test_indep_of_mu
#print axioms WheelRefine51.divisors_35
#print axioms WheelRefine51.moebius_35
#print axioms WheelRefine51.subfamily_A_pairGain_eq_two
#print axioms WheelRefine51.mergeGain_35_29_ge_two_subfamA
#print axioms WheelRefine51.step_gain_order_dependent_57
#print axioms D52Combined.prime_coprime_wheel_of_gt
#print axioms D52Combined.prime_singleton_floor_wheel_le_half
#print axioms D52Combined.A_mass_ge_P_band_of_le_half
#print axioms D52Combined.V_band_split_rough_comp
#print axioms D52Combined.A_mass_split_rough_comp
#print axioms D52Combined.roughCore_fibre_eq_singleton
#print axioms D52Combined.within_core_vacuous_on_rough
#print axioms D52Combined.roughCore_H_W_eq_moebius
#print axioms D52Combined.A_rough_eq_card
#print axioms D52Combined.roughCore_is_prime_at_sqrt
#print axioms D52Combined.roughCore_eq_neg_one_at_sqrt
#print axioms D52Combined.comp_only_pairing_leaves_rough_floor
#print axioms D52Combined.sq_sum_le_card_mul_sum_sq
#print axioms D52Combined.posPart_sq_le_max_bb2a
#print axioms D52Combined.posPart_cs_lower_bound
#print axioms D52Combined.net_sum_neg_despite_B_ge_two_A
#print axioms PrimeExit52.coprime_exit
#print axioms PrimeExit52.required_exits
#print axioms PrimeExit52.prime_isolated
#print axioms PrimeExit52.survivor_floor
#print axioms PrimeExit52.rough_exact
#print axioms PrimeExit52.unique_supply
#print axioms PrimeExit52.cover_primes
#print axioms D53Combined.DisjointMatching.matched_subset
#print axioms D53Combined.matching_exact_partition
#print axioms D53Combined.matching_preserves_signed_sum
#print axioms D53Combined.abs_sum_le_card_of_abs_le_one
#print axioms D53Combined.unmatched_card_ge_abs_signed_sum
#print axioms D53Combined.combined_wheel_cross_lower_bound
#print axioms D53Combined.combined_wheel_ps_lower_bound
#print axioms D53Combined.band_divisor_moves_empty
#print axioms D53Combined.prefix_divisor_edge_small_endpoint
#print axioms D53Combined.bipartite_hall_cut_bound
#print axioms D53Combined.bipartite_signed_sum_lower_bound
#print axioms D53Combined.prefix_divisor_matching_residual_floor
#print axioms Count53.plus
#print axioms Count53.minus
#print axioms Lock53.inside
#print axioms Lock53.lift_sign
#print axioms Lock53.preserves
#print axioms Lock53.survivor
#print axioms Lock53.floor_bound
#print axioms Lock53.growing_wheel
#print axioms Triple53.locked
#print axioms Triple53.triple
#print axioms Bridge53.combined_obstruction
#print axioms D54Sectors.sum_wheelFibreSum_eq_V
#print axioms D54Sectors.unique_large_prime_divisor
#print axioms D54Sectors.large_prime_cofactor_iff
#print axioms D54Sectors.large_prime_cofactor_moebius
#print axioms D54Sectors.V_eq_Vsmooth_add_Vlarge
#print axioms D54Sectors.V_large_eq_neg_sum_primes
#print axioms D54Sectors.V_eq_Vsmooth_sub_sum_primes
#print axioms D54Sectors.sum_primes_eq_order_grouped
#print axioms D54Sectors.M6_eq_V_add_M6_half
#print axioms D54Sectors.abs_M6_le_sum_dyadic_V
#print axioms Fixed54.witness
#print axioms Fixed54.nonzero
#print axioms Fixed54.coeff_nonzero
#print axioms Blocks54.telesc
#print axioms Blocks54.single
#print axioms Blocks54.exact_coeff
#print axioms Blocks54.no_fixed_balance
#print axioms Joint54.same
#print axioms Joint54.first_groups
#print axioms Joint54.kernel_expansion
#print axioms Joint54.kernel_error
#print axioms Drift55.c_pos
#print axioms Drift55.reg_at
#print axioms Drift55.reg_deriv
#print axioms Drift55.e_one
#print axioms Drift55.den_one
#print axioms Drift55.inv_deriv
#print axioms Drift55.second_coeff
#print axioms Jump55.pred_div
#print axioms Jump55.large_jump
#print axioms Jump55.smooth_jump
#print axioms D55Dynamics.V_eq_S_add_L_at
#print axioms D55Dynamics.centering_sum_eq_V
#print axioms D55Dynamics.centering_abs_lower_bound
#print axioms D55Dynamics.V_eq_sum_bandWeight
#print axioms D55Dynamics.V_step_exact
#print axioms D55Dynamics.V_interval_telescoping
#print axioms D55Dynamics.threshold_shift_exact_opposite
#print axioms D55Dynamics.composite_threshold_zero_migration
#print axioms D55Dynamics.prime_square_migration_exact
#print axioms D55Dynamics.prime_square_migration_cancels
#print axioms Restrict55.prime_factor
#print axioms Restrict55.weight
#print axioms Restrict55.step
#print axioms Restrict55.bridge
