import Total49
open Lean
run_cmd do
  let env ← getEnv
  for k in [``IsolatedCriterion49.mem_isolatedSet_iff, ``IsolatedCriterion49.legalEdge_symm, ``IsolatedCriterion49.one_mem_isolatedSet, ``IsolatedCriterion49.one_le_isolatedCount, ``IsolatedCriterion49.isolatedSet_subset_unmatched, ``IsolatedCriterion49.isolatedCount_le_U, ``IsolatedCriterion49.isolated_iff_prime_exchange, ``IsolatedCriterion49.isolated_prime_lt_missing_opp, ``IsolatedCriterion49.isolated_primorial_confinement, ``IsolatedCriterion49.isolated_has_plus_imp_17_dvd, ``IsolatedCriterion49.isolated_no_plus_imp_prime_lt_29, ``IsolatedCriterion49.isolated48_u_mem_isolatedSet, ``IsolatedCriterion49.isolatedCount_one, ``Rank49.sign, ``Rank49.goodFactor, ``Rank49.downward, ``Rank49.rankLimit, ``Rank49.countStrict, ``Rank49.count, ``Balance49.rankFromSplit, ``Balance49.tailSplit, ``Balance49.uniform, ``Progression49.dropSix, ``Progression49.tailOfAP, ``Progression49.allRanks, ``Progression49.strict, ``Total49.identify, ``Total49.below, ``Total49.uniformCost] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["IsolatedCriterion49","Rank49","Balance49","Progression49","Total49","MicaPacking48","Bridge48","Isolated48","Rewire48","Rematch47","Power46","Exponent47","Filter47","Dilation46","Dilation19Over13","FilteredPrefixInvolution"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"


