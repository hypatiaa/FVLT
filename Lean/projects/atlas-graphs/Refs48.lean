import Bridge48
open Lean
run_cmd do
  let env ← getEnv
  for k in [``Bridge48.unavoidable, ``Bridge48.asPacking, ``Bridge48.exactRemainder, ``Isolated48.forced, ``Isolated48.isolated, ``MicaPacking48.layerImbalance_le_unmatched, ``MicaPacking48.layer_sum_le_unmatched, ``MicaPacking48.eventual_below_sqrt_implies_mertens_half, ``MicaPacking48.eventual_rewire_implies_M_chi5_bound, ``Rewire48.weighted, ``Rewire48.prefixExact, ``Rewire48.cost, ``Rewire48.boundary, ``Rewire48.sameLayer, ``Rewire48.layerBill, ``Exponent47.stripFilters, ``Power46.power_iff] do
    let some ci := env.find? k | throwError "missing declaration"
    let some body := ci.value? (allowOpaque := true) | throwError "missing proof"
    for ref in body.getUsedConstants do
      if ["MicaPacking48","Bridge48","Isolated48","Rewire48","Rematch47","Power46","Exponent47","Filter47","Dilation46","Dilation19Over13","FilteredPrefixInvolution"].contains ref.getRoot.toString then
        IO.println s!"{k} <- {ref}"


