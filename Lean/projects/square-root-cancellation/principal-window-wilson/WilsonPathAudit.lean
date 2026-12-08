import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

private def band := `FVLT.AutomorphicTransfer.principal_band_cancellation
private def mertens := `FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window
private def polygon := `WilsonMechanism.wilson_from_polygon
private def consumer := `GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem

private def oldWilson := [
  `ZMod.wilsons_lemma,
  `Nat.prime_iff_fac_equiv_neg_one,
  `FiniteField.prod_univ_units_id_eq_neg_one]

private def forbidden := [
  `allChi, `rhOfAll, `riemannHypothesis, `riemannZeta_eq_zero_re,
  `LFunction_ne_zero_of_half_lt_re, `LFunction_eq_zero_re,
  `LFunction_eq_zero_re_of_isPrimitive, `UpperTheory.FinalTheorems.everyCharacter,
  `UpperTheory.FinalTheorems.everyCharacter_of_row,
  `UpperTheory.FinalTheorems.riemannHypothesis,
  `UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin,
  `UpperTheory.Top.every_character_of_green_v_win, `UpperTheory.Top.zeroFreeAll_of_topG,
  `Ratioque.CrystalBridge.allChiVCancellation_of_everyCharacter, `sorryAx]

private def expected := [
  band, consumer,
  `GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord,
  `GlobalTheory.DualFrobNil.isNil_dual_frobenius,
  `GlobalTheory.QLog.WindowMat.window_matrices,
  `UpperTheory.Lit.prismaticDieudonneHodge,
  `SelfIntersectionVolumeEstimates.topCovolSlim2_use_alt_alt,
  `UpperTheory.LiteratureTheorems.published_results_arithmetic,
  `UpperTheory.Comparison₂.core_gm, `Formalism.HC.level_of_tiedWin,
  `Ratioque.CrystalBridge.inv_LFunction_subpolynomial_of_rightNonvanishing,
  `Ratioque.CrystalBridge.twistedMertensCancellation_of_inv_bound]

private def trace (env : Environment) :
    IO (Std.HashMap Name ConstantInfo × List (Name × Name)) := do
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut calls := []
  let mut todo := #[mertens]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if declarations.contains name then continue
    let some decl := env.find? name
      | throw <| IO.userError s!"Unresolved dependency {name}"
    declarations := declarations.insert name decl
    for dep in decl.getUsedConstantsAsSet do
      if oldWilson.contains dep || dep == polygon then
        calls := (name, dep) :: calls
      unless declarations.contains dep do
        todo := todo.push dep
  return (declarations, calls)

private def check (env : Environment) (baseline : Bool) (fresh : Bool) : IO Unit := do
  let (declarations, calls) ← trace env
  IO.println s!"Reachable declarations from {mertens}: {declarations.size}"
  for (name, dep) in calls.reverse do
    IO.println s!"Wilson call: {name} -> {dep}"
  let allowedAxioms := [`propext, `Classical.choice, `Quot.sound]
  let mut axioms := []
  for (name, decl) in declarations.toList do
    if let .axiomInfo _ := decl then
      axioms := name :: axioms
      unless allowedAxioms.contains name do
        throw <| IO.userError s!"Unexpected axiom {name}"
  IO.println s!"Reachable axioms: {axioms}"
  for name in forbidden do
    if declarations.contains name then
      throw <| IO.userError s!"Unexpected RH/all-character dependency {name}"
  if baseline then
    unless declarations.contains `ZMod.wilsons_lemma && !declarations.contains polygon do
      throw <| IO.userError "The baseline should reach the original Wilson lemma only"
  else
    for name in oldWilson do
      if declarations.contains name then
        throw <| IO.userError s!"Mathlib Wilson proof still reachable: {name}"
    unless calls.contains (consumer, polygon) do
      throw <| IO.userError "The original congruence does not call the polygon theorem"
  for name in expected do
    unless declarations.contains name do
      throw <| IO.userError s!"Expected link missing: {name}"
    IO.println s!"Verified link: {name}"
  IO.println "Dependency audit PASS"
  (← IO.getStdout).flush
  if fresh then
    -- Replay's inductive constructor requires the entire mutual block.
    let mut kernelInputs := declarations
    let mut todo := #[`Eq]
    for (_, decl) in declarations.toList do
      match decl with
      | .inductInfo info => todo := todo ++ info.all.toArray
      | .ctorInfo info => todo := todo.push info.induct
      | _ => pure ()
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      if kernelInputs.contains name then continue
      let some decl := env.find? name
        | throw <| IO.userError s!"Unresolved kernel dependency {name}"
      kernelInputs := kernelInputs.insert name decl
      if let .axiomInfo _ := decl then
        unless allowedAxioms.contains name do
          throw <| IO.userError s!"Unexpected kernel axiom {name}"
      match decl with
      | .inductInfo info => todo := todo ++ info.all.toArray
      | .ctorInfo info => todo := todo.push info.induct
      | _ => pure ()
      for dep in decl.getUsedConstantsAsSet do
        unless kernelInputs.contains dep do
          todo := todo.push dep
    IO.println s!"Starting fresh kernel replay of {kernelInputs.size} declarations"
    (← IO.getStdout).flush
    let replayed ← (← mkEmptyEnvironment).replay kernelInputs
    for name in [mertens, band, consumer, polygon] do
      unless (replayed.find? name).isSome do
        throw <| IO.userError s!"Kernel did not replay {name}"
    IO.println s!"Fresh kernel replay PASS ({kernelInputs.size} declarations)"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := `PrincipalBand }] {} fun env =>
    check env (args.contains "baseline") (args.contains "fresh")
