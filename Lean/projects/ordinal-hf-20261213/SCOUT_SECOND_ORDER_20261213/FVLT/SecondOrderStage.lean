import FVLT.RelativeStage
import FVLT.PrimeStage

/-! The next successor stage in its coded, two-sorted form.

First-order quantifiers range over natural-number codes of HF; second-order
quantifiers range over the reals of `Sω1`.  Second-order parameters are
required to lie in `Sω1`.  This is the explicit coded presentation used for
the successor of the arithmetic stage, not a claim about all of `L`. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set
open FVLT.PrimeBoundary
open FVLT.PrimeBoundary.Hierarchy
open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open Formula
open SetFormula
open scoped Classical

set_option linter.style.haveILetI false

/-- Two-sorted formulas for the successor of the arithmetic stage:
arithmetic atoms on naturals, membership of a natural in a real, Boolean
connectives, natural quantifiers, and real quantifiers over `Sω1`. -/
inductive S2Formula
  | atom (a : Formula)
  | mem (i X : ℕ)
  | neg (φ : S2Formula)
  | disj (φ ψ : S2Formula)
  | someNat (i : ℕ) (φ : S2Formula)
  | someReal (X : ℕ) (φ : S2Formula)

/-- Second-order parameters are admissible exactly when they belong to the
previous stage. -/
def GoodSecondOrder (V : ℕ → Set ℕ) : Prop := ∀ X, V X ∈ Sω1

/-- Satisfaction for the coded successor language.  Natural quantifiers range
over all natural codes; real quantifiers range over `Sω1`. -/
def holds2 (v : ℕ → ℕ) (V : ℕ → Set ℕ) : S2Formula → Prop
  | .atom a => holds a v
  | .mem i X => v i ∈ V X
  | .neg φ => ¬ holds2 v V φ
  | .disj φ ψ => holds2 v V φ ∨ holds2 v V ψ
  | .someNat i φ => ∃ n, holds2 (Function.update v i n) V φ
  | .someReal X φ =>
      ∃ A, A ∈ Sω1 ∧ holds2 v (Function.update V X A) φ

/-- The coded successor stage.  A set is present when it is defined by one
such formula from finitely many real parameters in `Sω1`; the valuation `V`
supplies all second-order parameters, while natural parameters are definable
by numerals. -/
def Sω2 : Set (Set ℕ) :=
  {B | ∃ (φ : S2Formula) (V : ℕ → Set ℕ),
    GoodSecondOrder V ∧ ∀ n, n ∈ B ↔ holds2 (fun _ => n) V φ}

lemma empty_mem_Sω1 : (∅ : Set ℕ) ∈ Sω1 := by
  rw [Sω1_eq_H]
  refine ⟨Formula.neg (Formula.equal 0 0), fun n => ?_⟩
  simp [holds]

lemma Sω1_subset_Sω2 : Sω1 ⊆ Sω2 := by
  intro B hB
  rw [Sω1_eq_H] at hB
  rcases hB with ⟨a, ha⟩
  refine ⟨S2Formula.atom a, fun _ => ∅, ?_, fun n => ?_⟩
  · intro X
    exact empty_mem_Sω1
  · simpa [holds2] using ha n

/-- The diagonal index set of a listing of arithmetic formulas. -/
def diagonalIndex (f : ℕ → Formula) : Set ℕ :=
  {n | ¬ holds (f n) (fun _ => n)}

/-- Tarski's diagonal obstruction: a surjective listing cannot make its own
diagonal arithmetic. -/
theorem diagonalIndex_not_arithmetic (f : ℕ → Formula)
    (hf : Function.Surjective f) : diagonalIndex f ∉ arithmeticSets := by
  rintro ⟨a, ha⟩
  obtain ⟨n, rfl⟩ := hf a
  have hdiag : n ∈ diagonalIndex f ↔ ¬ holds (f n) (fun _ => n) := Iff.rfl
  have hmem := ha n
  exact iff_not_self (hmem.symm.trans hdiag)

/-- The remaining truth-coding obligation for the diagonal: a single formula
of the coded successor language, with admissible real parameters, defines
the diagonal uniformly in the input. -/
def CodedTruth (f : ℕ → Formula) : Prop :=
  ∃ (φ : S2Formula) (V : ℕ → Set ℕ),
    GoodSecondOrder V ∧ ∀ n,
      n ∈ diagonalIndex f ↔ holds2 (fun _ => n) V φ

lemma diagonalIndex_mem_Sω2_of_codedTruth (f : ℕ → Formula)
    (h : CodedTruth f) : diagonalIndex f ∈ Sω2 := by
  rcases h with ⟨φ, V, hV, hφ⟩
  exact ⟨φ, V, hV, hφ⟩

/-- Strict growth at the successor, conditional on the explicit truth-coding
obligation. -/
theorem Sω1_strict_subset_Sω2_of_codedTruth (f : ℕ → Formula)
    (hf : Function.Surjective f) (hcode : CodedTruth f) :
    Sω1 ⊂ Sω2 := by
  refine ⟨Sω1_subset_Sω2, ?_⟩
  intro hback
  have hD2 : diagonalIndex f ∈ Sω2 :=
    diagonalIndex_mem_Sω2_of_codedTruth f hcode
  have hD1 : diagonalIndex f ∈ Sω1 := hback hD2
  rw [Sω1_eq_H] at hD1
  exact diagonalIndex_not_arithmetic f hf hD1

/-- Prime-selection form of the coded successor. -/
def primeSω2 (e : ℕ ≃ Nat.Primes) : Family :=
  indexImage e '' Sω2

lemma indexPreimage_image (e : ℕ ≃ Nat.Primes) (A : Set ℕ) :
    indexPreimage e (indexImage e A) = A := by
  ext n
  simp [indexPreimage, indexImage]

lemma indexImage_injective (e : ℕ ≃ Nat.Primes) :
    Function.Injective (indexImage e) := by
  intro A B h
  have h' := congrArg (indexPreimage e) h
  rwa [indexPreimage_image, indexPreimage_image] at h'

lemma indexImage_mem_iff (e : ℕ ≃ Nat.Primes) (A : Set ℕ) (n : ℕ) :
    e n ∈ indexImage e A ↔ n ∈ A := by
  simp [indexImage]

lemma indexImage_subset_iff (e : ℕ ≃ Nat.Primes) (A B : Set ℕ) :
    indexImage e A ⊆ indexImage e B ↔ A ⊆ B := by
  constructor
  · intro h n hn
    have := h ((indexImage_mem_iff e A n).mpr hn)
    exact (indexImage_mem_iff e B n).mp this
  · intro h p hp
    have hn : e.symm p ∈ A := hp
    have hb : e.symm p ∈ B := h hn
    simpa [indexImage] using hb

lemma indexImage_mem_primeRealSection_iff (e : ℕ ≃ Nat.Primes)
    (A : Set ℕ) : indexImage e A ∈ primeRealSection e ↔ A ∈ Sω1 := by
  constructor
  · rintro ⟨B, hB, hEq⟩
    have hAB : A = B := indexImage_injective e hEq.symm
    simpa [hAB] using hB
  · intro hA
    exact ⟨A, hA, rfl⟩

lemma primeSω1_subset_primeSω2 (e : ℕ ≃ Nat.Primes) :
    primeRealSection e ⊆ primeSω2 e := by
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, Sω1_subset_Sω2 hA, rfl⟩

/-- The prime-coordinate witness for strict successor growth. -/
theorem prime_witness_of_codedTruth (e : ℕ ≃ Nat.Primes)
    (f : ℕ → Formula) (hf : Function.Surjective f)
    (hcode : CodedTruth f) :
    indexImage e (diagonalIndex f) ∈ primeSω2 e ∧
      indexImage e (diagonalIndex f) ∉ primeRealSection e := by
  have hD2 : diagonalIndex f ∈ Sω2 :=
    diagonalIndex_mem_Sω2_of_codedTruth f hcode
  have hD1 : diagonalIndex f ∉ Sω1 := by
    intro h
    rw [Sω1_eq_H] at h
    exact diagonalIndex_not_arithmetic f hf h
  constructor
  · exact ⟨diagonalIndex f, hD2, rfl⟩
  · intro hmem
    exact hD1 ((indexImage_mem_primeRealSection_iff e _).mp hmem)

/-- Strict successor growth transported to squarefree prime selections. -/
theorem primeSω1_strict_subset_primeSω2_of_codedTruth
    (e : ℕ ≃ Nat.Primes) (f : ℕ → Formula)
    (hf : Function.Surjective f) (hcode : CodedTruth f) :
    primeRealSection e ⊂ primeSω2 e := by
  refine ⟨primeSω1_subset_primeSω2 e, ?_⟩
  intro hback
  have hW := prime_witness_of_codedTruth e f hf hcode
  exact hW.2 (hback hW.1)

end FVLT.PrimeBoundary.Hierarchy.Constructible