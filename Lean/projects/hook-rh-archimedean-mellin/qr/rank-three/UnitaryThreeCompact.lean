import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.Algebra.Star.Unitary

namespace HookRH.Archimedean

example : IsTopologicalGroup (Matrix.unitaryGroup (Fin 3) ℂ) := inferInstance

example : BorelSpace (Matrix.unitaryGroup (Fin 3) ℂ) := inferInstance

/-- In the entrywise topology, the three-dimensional unitary group is a closed subset of
the compact product of unit disks. -/
theorem isCompact_unitaryThree :
    IsCompact (Matrix.unitaryGroup (Fin 3) ℂ : Set (Matrix (Fin 3) (Fin 3) ℂ)) := by
  have hdisks :
      IsCompact {A : Matrix (Fin 3) (Fin 3) ℂ | ∀ i j, A i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_closedBall (0 : ℂ) 1
  refine hdisks.of_isClosed_subset isClosed_unitary ?_
  intro A hA i j
  exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA i j)

instance instCompactSpaceUnitaryThree : CompactSpace (Matrix.unitaryGroup (Fin 3) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitaryThree

end HookRH.Archimedean
