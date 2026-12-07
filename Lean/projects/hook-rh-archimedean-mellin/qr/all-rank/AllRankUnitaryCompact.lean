import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Topology.Algebra.Star.Unitary

namespace HookRH.Archimedean

/-- The unitary group is closed inside the product of the compact entrywise unit disks. -/
theorem isCompact_unitary {n : ℕ} :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hdisks :
      IsCompact {A : Matrix (Fin n) (Fin n) ℂ | ∀ i j, A i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ =>
      isCompact_pi_infinite fun _ => isCompact_closedBall (0 : ℂ) 1
  refine hdisks.of_isClosed_subset isClosed_unitary ?_
  intro A hA i j
  exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA i j)

instance instCompactSpaceUnitary {n : ℕ} : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp isCompact_unitary

end HookRH.Archimedean
