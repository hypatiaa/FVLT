import FVLT.ForwardS2ToL1
import FVLT.ReverseL1ToS2

/-! Identification of the coded two-sorted successor stage `Sω2` with the
actual coded `Def(L_{ω+1})` real section `actualSω2`, together with
consequences for strict growth and squarefree prime selections. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set
open FVLT.PrimeBoundary
open FVLT.PrimeBoundary.Hierarchy
open FVLT.PrimeBoundary.Hierarchy.Constructible.Bridge
open FVLT.PrimeBoundary.Hierarchy.Constructible.Coding

/-- Unconditional raw/ordinal coding equivalence at `ω+1`. -/
theorem Sω1_eq_L1 : Sω1 = L1 := Bridge.domains

/-- Stage identification closes from the two separate satisfaction inclusions. -/
theorem stageIdentification : StageIdentification :=
  Set.Subset.antisymm Sω2_subset_actualSω2 actualSω2_subset_Sω2

theorem Sω2_eq_actualSω2 : Sω2 = actualSω2 := stageIdentification

/-- Strict successor growth for the actual constructible real section:
`L1 ⊂ actualSω2` (and `Sω1 ⊂ actualSω2`). -/
theorem Sω1_strict_subset_actualSω2 : Sω1 ⊂ actualSω2 := by
  rw [← Sω2_eq_actualSω2]
  exact Coding.Sω1_strict_subset_Sω2

theorem L1_strict_subset_actualSω2 : L1 ⊂ actualSω2 := by
  rw [← Sω1_eq_L1]
  exact Sω1_strict_subset_actualSω2

/-- Prime-selection form of the actual constructible successor stage. -/
def primeActualSω2 (e : ℕ ≃ Nat.Primes) : Family :=
  indexImage e '' actualSω2

theorem primeSω2_eq_primeActualSω2 (e : ℕ ≃ Nat.Primes) :
    primeSω2 e = primeActualSω2 e := by
  simp [primeSω2, primeActualSω2, Sω2_eq_actualSω2]

theorem prime_witness_actualSω2 (e : ℕ ≃ Nat.Primes) :
    indexImage e (diagonalIndex decodeFormula) ∈ primeActualSω2 e ∧
      indexImage e (diagonalIndex decodeFormula) ∉ primeRealSection e := by
  rw [← primeSω2_eq_primeActualSω2]
  exact Coding.prime_witness_Sω2 e

theorem primeSω1_strict_subset_primeActualSω2 (e : ℕ ≃ Nat.Primes) :
    primeRealSection e ⊂ primeActualSω2 e := by
  rw [← primeSω2_eq_primeActualSω2]
  exact Coding.primeSω1_strict_subset_primeSω2 e

end FVLT.PrimeBoundary.Hierarchy.Constructible
