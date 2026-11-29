import LogKernel
import Lean.Util.CollectAxioms

open Lean

/- Fail the replay if any of the upstream estimates or downstream kernel bounds
   acquires an axiom outside the ordinary mathlib foundation. -/
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for theoremName in #[``Salt.ExpSum.kusmin_landau, ``Salt.ExpSum.vdC_second_derivative,
      ``Salt.ExpSum.zeta_block_kusmin, ``Salt.ExpSum.zeta_block_vdC,
      ``SpacedTail.logKernel_near, ``SpacedTail.logKernel_bound] do
    let used ← Lean.collectAxioms theoremName
    let extra := used.filter fun n => !allowed.contains n
    unless extra.isEmpty do
      throwError "{theoremName} has unexpected transitive axioms: {extra}"
    logInfo m!"{theoremName}: transitive axioms {used}; extras {extra}"
