import Lean
import Lean.Util.FoldConsts

open Lean

private def oldWilson :=
  [`ZMod.wilsons_lemma, `Nat.prime_iff_fac_equiv_neg_one,
    `FiniteField.prod_univ_units_id_eq_neg_one, `ZMod.prod_Ico_one_prime]

private def polygon := `WilsonMechanism.wilson_from_polygon
private def frobenius := `GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem

/-- A serialized proof can only refer to its own module and its transitive imports.
Keep modules that can see any of the tracked declarations, using Lean's import order. -/
private def relevantModules (env : Environment) : IO (Array Bool) := do
  let mut owners : Std.HashSet Nat := {}
  for target in polygon :: oldWilson do
    let some idx := env.getModuleIdxFor? target
      | throw <| IO.userError s!"Missing module ownership for {target}"
    owners := owners.insert idx.toNat
  let mut relevant := #[]
  for idx in [:env.header.moduleData.size] do
    let mut keep := owners.contains idx
    for imported in env.header.moduleData[idx]!.imports do
      let some dep := env.getModuleIdx? imported.module
        | throw <| IO.userError s!"Missing module index for {imported.module}"
      unless dep.toNat < idx do
        throw <| IO.userError s!"Unexpected import order at {imported.module}"
      keep := keep || relevant[dep.toNat]!
    relevant := relevant.push keep
  return relevant

private def check (env : Environment) : IO Unit := do
  let relevant ← relevantModules env
  IO.println s!"Wilson lookup: {relevant.count true} candidate modules of {relevant.size}"
  (← IO.getStdout).flush
  let owner (n : Name) := ((env.getModuleIdxFor? n).map ModuleIdx.toNat).getD relevant.size
  let root := `FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut pending : Array (List Name) := Array.replicate (relevant.size + 1) []
  let mut highest := owner root
  pending := pending.set! highest [root]
  let mut inspected := 0
  let mut foundFrobenius := false
  -- Descending import order keeps proof reads for the same module together.
  while true do
    let n :: rest := pending[highest]! | do
      if highest == 0 then break
      highest := highest - 1
      continue
    pending := pending.set! highest rest
    let some decl := env.find? n | throw <| IO.userError s!"Unresolved constant {n}"
    if oldWilson.contains n then throw <| IO.userError s!"Old Wilson proof reachable: {n}"
    inspected := inspected + 1
    if inspected % 100000 == 0 then
      IO.println s!"Inspected {inspected} declarations"
      (← IO.getStdout).flush
    for dep in decl.getUsedConstantsAsSet do
      if dep == polygon then
        IO.println s!"Wilson call: {n} -> {dep}"
        if n == frobenius then foundFrobenius := true
      if seen.contains dep then continue
      seen := seen.insert dep
      let index := owner dep
      if index < relevant.size && !relevant[index]! then continue
      pending := pending.modify index (dep :: ·)
      highest := max highest index
  unless foundFrobenius do
    throw <| IO.userError "Missing direct edge from the Frobenius theorem to the polygon theorem"
  IO.println s!"Scoped Wilson proof-term scan PASS ({inspected} inspected declarations)"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := `PrincipalBand }] {} check
