import Order58
import Mean58
import Band58
import Same58
import Threshold58
import Family58
import Robin58
import D58Residue
import Wilson59
import Floor59
import D59Energy
import Track59
import Paper59

open Lean
run_cmd do
  let env ← getEnv
  for k in [``Order58.single, ``Order58.delta, ``Order58.resolution, ``Order58.select, ``Order58.fibre, ``Order58.band, ``Mean58.local_sum, ``Mean58.rough_total, ``Mean58.shifted, ``Mean58.opposite, ``Band58.decompose, ``Band58.original, ``Band58.aggregate, ``Same58.strip, ``Same58.small, ``Same58.table, ``Same58.same, ``Threshold58.through16, ``Threshold58.at17, ``Family58.coordinates, ``Family58.exactOrder, ``Family58.family, ``Robin58.mass, ``Robin58.budget, ``D58Residue.euler_prod_eq_sum_powerset, ``D58Residue.divisor_center_zero_saving, ``D58Residue.fluctuation_bound_implies_M_bound, ``D58Residue.zero_freq_eq_sum_indexed_orders, ``D58Residue.indexed_centering_invariance, ``Wilson59.address, ``Wilson59.collision, ``Wilson59.pair41, ``Floor59.unit_term, ``Floor59.small_count, ``Floor59.cost_floor, ``D59Energy.zero_energy_eq_diag_add_cross, ``D59Energy.diag_energy_ge_L1, ``D59Energy.diag_energy_ge_singletons, ``D59Energy.diag_energy_ge_single_order_sq, ``D59Energy.order_cauchy_schwarz_ceiling, ``D59Energy.robin_cauchy_schwarz_deficit, ``Track59.shared, ``Track59.same_position, ``Track59.first_position, ``Paper59.indices, ``Paper59.m_one, ``Paper59.s_one, ``Paper59.scalar, ``Paper59.first_prime] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["Band58", "D58Residue", "D59Energy", "Family58", "Floor59", "Mean58", "Order58", "Paper59", "Robin58", "Rough57", "Same58", "Threshold58", "Track59", "Wheel57", "Wilson59"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"
#print axioms Order58.single
#print axioms Order58.delta
#print axioms Order58.resolution
#print axioms Order58.select
#print axioms Order58.fibre
#print axioms Order58.band
#print axioms Mean58.local_sum
#print axioms Mean58.rough_total
#print axioms Mean58.shifted
#print axioms Mean58.opposite
#print axioms Band58.decompose
#print axioms Band58.original
#print axioms Band58.aggregate
#print axioms Same58.strip
#print axioms Same58.small
#print axioms Same58.table
#print axioms Same58.same
#print axioms Threshold58.through16
#print axioms Threshold58.at17
#print axioms Family58.coordinates
#print axioms Family58.exactOrder
#print axioms Family58.family
#print axioms Robin58.mass
#print axioms Robin58.budget
#print axioms D58Residue.euler_prod_eq_sum_powerset
#print axioms D58Residue.divisor_center_zero_saving
#print axioms D58Residue.fluctuation_bound_implies_M_bound
#print axioms D58Residue.zero_freq_eq_sum_indexed_orders
#print axioms D58Residue.indexed_centering_invariance
#print axioms Wilson59.address
#print axioms Wilson59.collision
#print axioms Wilson59.pair41
#print axioms Floor59.unit_term
#print axioms Floor59.small_count
#print axioms Floor59.cost_floor
#print axioms D59Energy.zero_energy_eq_diag_add_cross
#print axioms D59Energy.diag_energy_ge_L1
#print axioms D59Energy.diag_energy_ge_singletons
#print axioms D59Energy.diag_energy_ge_single_order_sq
#print axioms D59Energy.order_cauchy_schwarz_ceiling
#print axioms D59Energy.robin_cauchy_schwarz_deficit
#print axioms Track59.shared
#print axioms Track59.same_position
#print axioms Track59.first_position
#print axioms Paper59.indices
#print axioms Paper59.m_one
#print axioms Paper59.s_one
#print axioms Paper59.scalar
#print axioms Paper59.first_prime
