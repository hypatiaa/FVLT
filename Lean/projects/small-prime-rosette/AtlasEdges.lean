import CheckRoutes
import Lean

/- Read the immediate project references in the compiled *body* of each named theorem.
    Library and generated helper references are omitted from this human-facing edge list. -/
run_cmd do
  let env ← Lean.getEnv
  let roots := [
    `RosetteSmallPrime.arc_rarity_iff_RH, `RosetteSmallPrime.tick_arc_difference,
    `RosetteSmallPrime.Arc.fair_clock_discrepancy_width, `RosetteSmallPrime.Arc.circle_discrepancy_width,
    `RosetteSmallPrime.Arc.circle_discrepancy_sharp,
    `RosetteSmallPrime.tick_rarity_iff_RH, `RosetteSmallPrime.core_growth_iff_RH,
    `RosetteSmallPrime.core_growth_to_mertens, `RosetteSmallPrime.core_growth_iff_tick_rarity,
    `RosetteSmallPrime.fair_subpower, `RosetteSmallPrime.ClockFourth.fair_fourth_le,
    `RosetteSmallPrime.low_rarity_iff_RH, `RosetteSmallPrime.high_tail_subpower]
  for src in roots do
    let some val := (env.find? src).bind (fun ci => ci.value? true) | throwError "missing proof body {src}"
    for tgt in val.getUsedConstants do
      let n := tgt.toString
      if n.startsWith "Rosette" || n.startsWith "RHConnections" then
        Lean.logInfo m!"{src} -> {tgt}"
