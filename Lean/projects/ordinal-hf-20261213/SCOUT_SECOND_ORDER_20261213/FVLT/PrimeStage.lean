import FVLT.StageSemantics
import FVLT.HierarchyGrowth

/-! Prime-selection form of the `S_{ω+1}` stage and its Boolean closure. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set MeasureTheory
open FVLT.PrimeBoundary
open FVLT.PrimeBoundary.Hierarchy
open FVLT.PrimeBoundary.Hierarchy.Arith

set_option linter.style.haveILetI false

/-- Transport an index set to a prime selection. -/
def indexImage (e : ℕ ≃ Nat.Primes) (A : Set ℕ) : Selection :=
  {p | e.symm p ∈ A}

/-- The inverse transport. -/
def indexPreimage (e : ℕ ≃ Nat.Primes) (S : Selection) : Set ℕ :=
  {n | e n ∈ S}

lemma indexImage_preimage (e : ℕ ≃ Nat.Primes) (S : Selection) :
    indexImage e (indexPreimage e S) = S := by
  ext p
  simp [indexImage, indexPreimage]

/-- The prime selections definable over HF with HF parameters. -/
def primeRealSection (e : ℕ ≃ Nat.Primes) : Family :=
  indexImage e '' realSection

/-- The prime selections defined by arithmetic formulas. -/
def primeH (e : ℕ ≃ Nat.Primes) : Family :=
  (arithmetic e).total

/-- Boolean closure of the arithmetic stage with finite selections. -/
def Bω1 (e : ℕ ≃ Nat.Primes) : Family :=
  generateSetAlgebra (finiteSelections ∪ primeRealSection e)

lemma indexImage_arithmeticSets (e : ℕ ≃ Nat.Primes) (A : Set ℕ) :
    A ∈ arithmeticSets ↔ indexImage e A ∈ (arithmetic e).total := by
  constructor
  · rintro ⟨a, ha⟩
    have heq : meaning e a = indexImage e A := by
      ext p
      simp [meaning, indexImage, ha]
    rw [all_formulas]
    exact ⟨a, heq⟩
  · intro h
    rw [all_formulas] at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, fun n => ?_⟩
    have hmem := congrArg (fun S : Selection => e n ∈ S) ha
    simpa [meaning, indexImage] using hmem.symm

lemma primeRealSection_eq_image_arithmeticSets (e : ℕ ≃ Nat.Primes) :
    primeRealSection e = indexImage e '' arithmeticSets := by
  unfold primeRealSection
  have h : realSection = arithmeticSets := Sω1_eq_H
  rw [h]

lemma primeRealSection_eq_total (e : ℕ ≃ Nat.Primes) :
    primeRealSection e = (arithmetic e).total := by
  rw [primeRealSection_eq_image_arithmeticSets]
  ext S
  constructor
  · rintro ⟨A, hA, rfl⟩
    exact (indexImage_arithmeticSets e A).mp hA
  · intro hS
    refine ⟨indexPreimage e S, ?_, indexImage_preimage e S⟩
    apply (indexImage_arithmeticSets e _).mpr
    rwa [indexImage_preimage]

lemma primeRealSection_eq_H (e : ℕ ≃ Nat.Primes) :
    primeRealSection e = primeH e :=
  primeRealSection_eq_total e

lemma Bω1_eq_total (e : ℕ ≃ Nat.Primes) :
    Bω1 e = (arithmetic e).total := by
  unfold Bω1
  apply Set.Subset.antisymm
  · apply (arithmetic e).total_algebra.generateSetAlgebra_subset
    apply Set.union_subset
    · exact (arithmetic e).total_base
    · rw [primeRealSection_eq_total]
  · rw [← primeRealSection_eq_total]
    exact subset_union_right.trans self_subset_generateSetAlgebra

lemma Bω1_eq_H (e : ℕ ≃ Nat.Primes) : Bω1 e = primeH e :=
  Bω1_eq_total e

end FVLT.PrimeBoundary.Hierarchy.Constructible