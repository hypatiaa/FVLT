import D56Coupling
import Coupled56
import Scales56
import Wheel56
import Wheel57
import Rough57
import D57Lifts
import Fibre57

open Lean
run_cmd do
  let env ← getEnv
  for k in [``D56Coupling.arrival_eq_zero_of_two_dvd, ``D56Coupling.arrival_mul_departure_eq_zero, ``D56Coupling.step_sq_eq_arrival_sq_add_departure_sq, ``D56Coupling.moebius_mul_prime, ``D56Coupling.arrival_eq_ite_cut3, ``D56Coupling.arrival_sub_departure_eq_cut3, ``D56Coupling.block_energy_covariance_identity, ``D56Coupling.interval_cauchy_schwarz_bound, ``D56Coupling.aligned_signflip_parallelogram, ``D56Coupling.V_eq_M6_sub_M6_half, ``Coupled56.diff, ``Coupled56.total, ``Coupled56.dilation, ``Scales56.vz, ``Scales56.scales, ``Scales56.count3, ``Scales56.balance, ``Wheel56.base, ``Wheel56.remove, ``Wheel56.wheel, ``Wheel57.step, ``Wheel57.stepDiv, ``Wheel57.prime_mul, ``Wheel57.insert_prime, ``Wheel57.unique_echo, ``Wheel57.local_echo, ``Wheel57.inversion, ``Rough57.excluded, ``Rough57.included, ``Rough57.classify, ``Rough57.rough, ``D57Lifts.lift_count_eq_p, ``D57Lifts.lift_div_p_card_eq_one, ``D57Lifts.lift_split_p_minus_one_vs_one, ``D57Lifts.totient_lift_conservation, ``D57Lifts.full_roots_sum_zero, ``D57Lifts.full_roots_lift_conservation, ``D57Lifts.moebius_not_periodic, ``Fibre57.per_residue] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Coupled56", "D55Dynamics", "D56Coupling", "D57Lifts", "Fibre57", "Restrict55", "Rough57", "Scales56", "Wheel56", "Wheel57"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms D56Coupling.arrival_eq_zero_of_two_dvd
#print axioms D56Coupling.arrival_mul_departure_eq_zero
#print axioms D56Coupling.step_sq_eq_arrival_sq_add_departure_sq
#print axioms D56Coupling.moebius_mul_prime
#print axioms D56Coupling.arrival_eq_ite_cut3
#print axioms D56Coupling.arrival_sub_departure_eq_cut3
#print axioms D56Coupling.block_energy_covariance_identity
#print axioms D56Coupling.interval_cauchy_schwarz_bound
#print axioms D56Coupling.aligned_signflip_parallelogram
#print axioms D56Coupling.V_eq_M6_sub_M6_half
#print axioms Coupled56.diff
#print axioms Coupled56.total
#print axioms Coupled56.dilation
#print axioms Scales56.vz
#print axioms Scales56.scales
#print axioms Scales56.count3
#print axioms Scales56.balance
#print axioms Wheel56.base
#print axioms Wheel56.remove
#print axioms Wheel56.wheel
#print axioms Wheel57.step
#print axioms Wheel57.stepDiv
#print axioms Wheel57.prime_mul
#print axioms Wheel57.insert_prime
#print axioms Wheel57.unique_echo
#print axioms Wheel57.local_echo
#print axioms Wheel57.inversion
#print axioms Rough57.excluded
#print axioms Rough57.included
#print axioms Rough57.classify
#print axioms Rough57.rough
#print axioms D57Lifts.lift_count_eq_p
#print axioms D57Lifts.lift_div_p_card_eq_one
#print axioms D57Lifts.lift_split_p_minus_one_vs_one
#print axioms D57Lifts.totient_lift_conservation
#print axioms D57Lifts.full_roots_sum_zero
#print axioms D57Lifts.full_roots_lift_conservation
#print axioms D57Lifts.moebius_not_periodic
#print axioms Fibre57.per_residue
