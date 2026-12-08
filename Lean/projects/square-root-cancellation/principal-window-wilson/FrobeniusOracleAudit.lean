import Development.AbelianVarietyTheory.Proofs.DivisorProofs.ConstantCoeffPIterateInvariantDerivationCoordStatement
import Lean.Util.FoldConsts

open Lean Elab Command

#print axioms GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem
#print axioms GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord

run_cmd do
  let env ← getEnv
  let wrapper := `GlobalTheory.T.constantCoeff_pIterate_invariantDerivation_coord
  let frobenius := `GlobalTheory.FrobIter.constantCoeff_iterate_invDer_X_sub_mem
  let oracle := `WilsonMechanism.wilson_from_polygon
  for (parent, child) in [(wrapper, frobenius), (frobenius, oracle)] do
    let some decl := env.find? parent | throwError "Missing declaration {parent}"
    unless decl.getUsedConstantsAsSet.contains child do
      throwError "Missing direct proof dependency {parent} -> {child}"
    logInfo m!"Verified direct proof dependency {parent} -> {child}"
