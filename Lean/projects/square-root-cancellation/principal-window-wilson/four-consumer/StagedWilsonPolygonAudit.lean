import Lean
import Lean.Util.FoldConsts

open Lean

private def polygon : Name := `WilsonMechanism.wilson_from_polygon
private def frobenius : Name := `GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem
private def mertens : Name := `FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window
private def band : Name := `FVLT.AutomorphicTransfer.principal_band_cancellation
private def oldWilson : List Name :=
  [`ZMod.wilsons_lemma, `Nat.prime_iff_fac_equiv_neg_one,
   `FiniteField.prod_univ_units_id_eq_neg_one, `ZMod.prod_Ico_one_prime]

/-- Keep only modules that transitively import `WilsonMechanism` (contains `wilson_from_polygon`). -/
private def polygonRelevantModules (env : Environment) : IO (Array Bool) := do
  let some polyIdx := env.getModuleIdxFor? polygon
    | throw <| IO.userError s!"Missing module ownership for {polygon}"
  let hdmMod := `Formalism.PieriBlockIdeals.PieriColumnMinors.HeightDescentMinors
  IO.println s!"HeightDescentMinors in import header: {(env.getModuleIdx? hdmMod).isSome}"
  let mut relevant := #[]
  for idx in [:env.header.moduleData.size] do
    let mut keep := idx == polyIdx.toNat
    for imported in env.header.moduleData[idx]!.imports do
      let some dep := env.getModuleIdx? imported.module
        | throw <| IO.userError s!"Missing module index for {imported.module}"
      unless dep.toNat < idx do
        throw <| IO.userError s!"Unexpected import order at {imported.module}"
      keep := keep || relevant[dep.toNat]!
    relevant := relevant.push keep
  return relevant

private def check (env : Environment) : IO Unit := do
  let relevant ← polygonRelevantModules env
  IO.println s!"Polygon-scoped lookup: {relevant.count true} candidate modules of {relevant.size}"
  (← IO.getStdout).flush
  let owner (n : Name) := ((env.getModuleIdxFor? n).map ModuleIdx.toNat).getD relevant.size
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert mertens
  let mut pending : Array (List Name) := Array.replicate (relevant.size + 1) []
  let mut highest := owner mertens
  pending := pending.set! highest [mertens]
  let mut inspected := 0
  let mut polygonCalls : List Name := []
  let checkpoints : List Name := [
    mertens,
    band,
    `FVLT.AutomorphicTransfer.principal_zero_free,
    `FVLT.AutomorphicTransfer.principal_window,
    `UpperTheory.Lit.prismaticDieudonneHodge,
    `GlobalTheory.QLog.WindowMat.window_matrices,
    `GlobalTheory.DualFrobNil.isNil_dual_frobenius,
    `GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord,
    frobenius
  ]
  let mut reachedCheckpoints : Std.HashSet Name := {}
  while true do
    let n :: rest := pending[highest]! | do
      if highest == 0 then break
      highest := highest - 1
      continue
    pending := pending.set! highest rest
    let some decl := env.find? n | throw <| IO.userError s!"Unresolved constant {n}"
    if oldWilson.contains n then
      throw <| IO.userError s!"Old Wilson proof reachable: {n}"
    if checkpoints.contains n then
      reachedCheckpoints := reachedCheckpoints.insert n
    inspected := inspected + 1
    if inspected % 25000 == 0 then
      IO.println s!"Inspected {inspected} declarations"
      (← IO.getStdout).flush
    for dep in decl.getUsedConstantsAsSet do
      if dep == polygon then
        IO.println s!"Wilson call: {n} -> {dep}"
        polygonCalls := n :: polygonCalls
      if seen.contains dep then continue
      seen := seen.insert dep
      let index := owner dep
      if index < relevant.size && !relevant[index]! then continue
      pending := pending.modify index (dep :: ·)
      highest := max highest index
  for cp in checkpoints do
    unless reachedCheckpoints.contains cp do
      throw <| IO.userError s!"Checkpoint missing along polygon-scoped closure: {cp}"
    IO.println s!"Verified checkpoint: {cp}"
  unless polygonCalls.contains frobenius do
    throw <| IO.userError s!"Missing Frobenius call {frobenius} -> {polygon}"
  IO.println s!"Total direct calls to {polygon} from {mertens}: {polygonCalls.length}"
  IO.println s!"Staged Wilson polygon proof-term audit PASS ({inspected} inspected declarations, 0 old Wilson)"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := `PrincipalBand }] {} check
