import PrincipalHost
import FixedCharacterBand
import Lean.Util.FoldConsts

/-! The principal automorphic window implies FVLT's sharp Möbius band
bound. Both transfers specialize to one character. -/

namespace FVLT.AutomorphicTransfer

theorem principal_band_cancellation : Ratioque.CrystalBridge.VCancellation :=
  Ratioque.CrystalBridge.twistedVCancellation_of_rightNonvanishing
    (1 : DirichletCharacter ℂ 1) (fun s hs _ => principal_lfunction_ne_zero s hs)

theorem mertens_cancellation_from_principal_window : Ratioque.CrystalBridge.MertensCancellation :=
  Ratioque.CrystalBridge.mertensCancellation_of_VCancellation principal_band_cancellation

#print axioms principal_window
#print axioms principal_zero_free
#print axioms principal_band_cancellation
#print axioms mertens_cancellation_from_principal_window

end FVLT.AutomorphicTransfer

open Lean Elab Command

/-- Follow the defining values and types of reachable declarations. -/
private def principalDependencies (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let next := todo.back!
    todo := todo.pop
    if seen.contains next then continue
    seen := seen.insert next
    if let some decl := env.find? next then
      for dep in decl.getUsedConstantsAsSet do
        unless seen.contains dep do
          todo := todo.push dep
  return seen

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let deps := principalDependencies env `FVLT.AutomorphicTransfer.principal_band_cancellation
  for name in [
      "allChi", "rhOfAll", "riemannHypothesis", "riemannZeta_eq_zero_re",
      "LFunction_ne_zero_of_half_lt_re", "LFunction_eq_zero_re",
      "UpperTheory.FinalTheorems.everyCharacter",
      "UpperTheory.FinalTheorems.everyCharacter_of_row",
      "UpperTheory.FinalTheorems.riemannHypothesis",
      "UpperTheory.LiteratureTheorems.every_character_of_literature_of_vWin",
      "UpperTheory.Top.every_character_of_green_v_win",
      "UpperTheory.Top.zeroFreeAll_of_topG",
      "Ratioque.CrystalBridge.allChiVCancellation_of_everyCharacter",
      "sorryAx"] do
    if deps.contains name.toName then
      throwError "Unexpected dependency {name}"
  for name in [
      "UpperTheory.Comparison₂.core_gm",
      "Formalism.HC.level_of_tiedWin",
      "Ratioque.CrystalBridge.inv_LFunction_subpolynomial_of_rightNonvanishing",
      "Ratioque.CrystalBridge.twistedMertensCancellation_of_inv_bound"] do
    unless deps.contains name.toName do
      throwError "Expected dependency missing: {name}"
  logInfo m!"Dependency audit PASS across {deps.size} reachable constants"
