import Lean

open Lean

private def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

private def edges (info : ConstantInfo) : NameSet := Id.run do
  let used := info.getUsedConstantsAsSet
  match info with
  | .inductInfo i => return used ++ NameSet.ofList i.all
  | .ctorInfo c => return used.insert c.induct
  | .recInfo r =>
    return r.rules.foldl (fun acc rule =>
      (acc.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet) used
  | _ => return used

private def closure (env : Environment) (root : Name) : IO (Std.HashSet Name) := do
  let mut pending := [root]
  let mut seen : Std.HashSet Name := {}
  repeat
    let n :: rest := pending | break
    pending := rest
    unless seen.contains n do
      let some info := env.find? n | throw <| IO.userError s!"Missing declaration: {n}"
      seen := seen.insert n
      if let .axiomInfo _ := info then
        unless allowedAxioms.contains n do
          throw <| IO.userError s!"Unexpected axiom under {root}: {n}"
      for dep in edges info do
        unless seen.contains dep do pending := dep :: pending
  return seen

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `FourEstimate}] {} (level := .private)
  let root := `AtlasLog.ConductorFour.four_away_three_log21
  let seen ← closure env root
  for n in [`AtlasLog.odd_three_log21, `RiemannHypothesis, `riemannHypothesis, `allChi, `Ratioque.CrystalBridge.EveryCharacter] do
    if seen.contains n then throw <| IO.userError s!"Unexpected dependency under {root}: {n}"
  for n in [`AtlasLog.ConductorFour.four_completed_selected_zero, `AtlasLog.ConductorFour.four_slope_positivity,
            `AtlasLog.ConductorFour.four_nonzero_region, `AtlasLog.ConductorFour.four_reciprocal_subpower,
            `AtlasLog.ConductorFour.four_finite_rectangle, `AtlasLog.ConductorFour.four_quantitative_mertens,
            `AtlasLog.ConductorFour.full_four_log21, `AtlasLog.ConductorFour.restricted_of_full] do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency under {root}: {n}"
  IO.println s!"PASS {root}, {seen.size} declarations in closure, all eight proof steps reached."
  IO.println s!"Excluded RiemannHypothesis, riemannHypothesis, allChi and EveryCharacter. Axioms: {allowedAxioms.filter seen.contains}"
