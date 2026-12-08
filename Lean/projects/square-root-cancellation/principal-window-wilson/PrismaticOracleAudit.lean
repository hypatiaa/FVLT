import Development.AutomorphicArithmetic.ThetaCorrespondence.PrismaticDieudonne.PrismaticDieudonneHodge
import Lean.Util.FoldConsts

open Lean Elab Command

#print axioms UpperTheory.Lit.prismaticDieudonneHodge

/-- Follow compiled proof values and types in the prismatic construction. -/
private def dependencies (env : Environment) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some decl := env.find? n then
      for dep in decl.getUsedConstantsAsSet do
        unless seen.contains dep do
          todo := todo.push dep
  return seen

set_option maxHeartbeats 0 in
run_cmd do
  let deps := dependencies (← getEnv) `UpperTheory.Lit.prismaticDieudonneHodge
  for n in [`GlobalTheory.QLog.WindowMat.window_matrices,
      `GlobalTheory.T.isNil_dual_frobenius_alt, `GlobalTheory.DualFrobNil.isNil_dual_frobenius,
      `GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord,
      `GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem,
      `WilsonMechanism.wilson_from_polygon] do
    unless deps.contains n do
      throwError "Missing prismatic proof dependency {n}"
    logInfo m!"Verified prismatic proof dependency {n}"
  for n in [`ZMod.wilsons_lemma, `Nat.prime_iff_fac_equiv_neg_one,
      `FiniteField.prod_univ_units_id_eq_neg_one, `sorryAx] do
    if deps.contains n then throwError "Unexpected prismatic proof dependency {n}"
  logInfo m!"Prismatic dependency audit PASS across {deps.size} declarations"
