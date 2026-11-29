import FVLTArithmeticMovesV1
import FVLTArithmeticPartialMovesV1
import FVLTArtanhRemainderV1
import FVLTAtlasLatticeV1
import FVLTAtomLatticeV1
import FVLTColoredMovesV1
import FVLTCoordinateEquivalenceV1
import FVLTCoprimeHasseV1
import FVLTCoprimeProductV1
import FVLTDFTPeriodMaskV1
import FVLTDivisorAtlasV1
import FVLTDivisorCombV1
import FVLTDivisorCrossPrimeSpinV1
import FVLTDivisorLadderEmbeddingV1
import FVLTDivisorSl2TripleV1
import FVLTFinitePrimeProductV1
import FVLTHasseGraphV1
import FVLTHassePrimeOperatorsV1
import FVLTHasseSharpNilpotenceV1
import FVLTHasseWeightOperatorV1
import FVLTInstrumentClockV1
import FVLTLocalCombV1
import FVLTOmegaV1
import FVLTPairwiseHasseDistanceV1
import FVLTPartialMovesV1
import FVLTPrimeCoordinateMovesV1
import FVLTPrimeTensorRealizationV1
import FVLTRule30WindowBridgeV1
import FVLTVernierAsymptoticV1
import FVLTVernierErrorV1
import FVLTVernierLowerErrorV1
import FVLTVernierOrderV1
import FVLTVernierZetaV1
open Lean Elab Command

/- For every constant declared in the linked modules, collect its axioms; print a per-module summary
and any constant whose axioms leave {propext, Classical.choice, Quot.sound}. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mods : List Name := [`FVLTArithmeticMovesV1,`FVLTArithmeticPartialMovesV1,`FVLTArtanhRemainderV1,`FVLTAtlasLatticeV1,`FVLTAtomLatticeV1,`FVLTColoredMovesV1,`FVLTCoordinateEquivalenceV1,`FVLTCoprimeHasseV1,`FVLTCoprimeProductV1,`FVLTDFTPeriodMaskV1,`FVLTDivisorAtlasV1,`FVLTDivisorCombV1,`FVLTDivisorCrossPrimeSpinV1,`FVLTDivisorLadderEmbeddingV1,`FVLTDivisorSl2TripleV1,`FVLTFinitePrimeProductV1,`FVLTHasseGraphV1,`FVLTHassePrimeOperatorsV1,`FVLTHasseSharpNilpotenceV1,`FVLTHasseWeightOperatorV1,`FVLTInstrumentClockV1,`FVLTLocalCombV1,`FVLTOmegaV1,`FVLTPairwiseHasseDistanceV1,`FVLTPartialMovesV1,`FVLTPrimeCoordinateMovesV1,`FVLTPrimeTensorRealizationV1,`FVLTRule30WindowBridgeV1,`FVLTVernierAsymptoticV1,`FVLTVernierErrorV1,`FVLTVernierLowerErrorV1,`FVLTVernierOrderV1,`FVLTVernierZetaV1
]
  let mut total : Nat := 0
  let mut bad : Nat := 0
  for m in mods do
    let some idx := env.getModuleIdx? m | logInfo m!"MISSING module {m}"
    let mut n : Nat := 0
    let mut used : NameSet := {}
    for (c, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? c == some idx then
        n := n + 1
        let axs ← liftCoreM (Lean.collectAxioms c)
        for a in axs do
          used := used.insert a
          unless std.contains a do
            bad := bad + 1
            logInfo m!"NONSTANDARD {c}: {a}"
    total := total + n
    logInfo m!"{m}: {n} constants, axioms {used.toList}"
  logInfo m!"TOTAL {total} constants, nonstandard {bad}"
