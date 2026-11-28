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
  let env ← importModules #[{module := `ProductEstimate}] {} (level := .private)
  let root := `AtlasLog.ProductTwelve.prefix21
  let seen ← closure env root
  for n in [`RiemannHypothesis, `riemannHypothesis, `allChi, `Ratioque.CrystalBridge.EveryCharacter,
            `AtlasLog.PartIComparison12, `AtlasLog.LongWindow12] do
    if seen.contains n then throw <| IO.userError s!"Unexpected dependency under {root}: {n}"
  for n in [`AtlasLog.ProductTwelve.product_primitive, `AtlasLog.ProductTwelve.product_even,
            `AtlasLog.ProductTwelve.product_slope_positivity, `AtlasLog.ProductTwelve.product_nonzero_region,
            `AtlasLog.ProductTwelve.product_reciprocal_subpower, `AtlasLog.ProductTwelve.product_finite_rectangle,
            `AtlasLog.ProductTwelve.product_quantitative_mertens, `AtlasLog.ProductTwelve.product_log21,
            `AtlasLog.principal_twist21, `AtlasLog.odd_three_log21,
            `AtlasLog.ConductorFour.four_away_three_log21, `AtlasLog.ConductorFour.prefix21_iff_product_twist] do
    unless seen.contains n do throw <| IO.userError s!"Missing dependency under {root}: {n}"
  IO.println s!"PASS {root}: {seen.size} declarations, all four character proofs and all named steps reached."
  IO.println s!"No RH, allChi, EveryCharacter or long-window hypothesis in closure. Axioms: {allowedAxioms.filter seen.contains}"
