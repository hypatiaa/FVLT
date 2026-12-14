import FVLT.FormulaFreeVars
import FVLT.BitArithmeticClosed
import FVLT.HFPurity

/-! Satisfaction transfer between arithmetic formulas and membership formulas
on the hereditarily finite Ackermann model, with ordinal-coded input. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open Formula
open SetFormula
open scoped Classical

set_option linter.style.haveILetI false

/-- Translate an arithmetic formula into the pure membership language. -/
def transArith : Formula → SetFormula
  | Formula.numeral i n => numF i n
  | Formula.equal i j => SetFormula.equal (.var i) (.var j)
  | Formula.plus i j k => addF i j k
  | Formula.times i j k => mulF i j k
  | Formula.neg a => SetFormula.neg (transArith a)
  | Formula.disj a b => SetFormula.disj (transArith a) (transArith b)
  | Formula.someNat i a =>
      SetFormula.some i (both (ordF i) (transArith a))

lemma holds_transArith (a : Formula) (v : ℕ → ℕ) :
    holds a v ↔ sat (coded v) (transArith a) := by
  induction a generalizing v
  case numeral i n =>
      simp only [transArith, holds]
      rw [num_iff]
      change v i = n ↔ ordinalCode (v i) = ordinalCode n
      exact ordinalCode_injective.eq_iff.symm
  case equal i j =>
      change v i = v j ↔ ordinalCode (v i) = ordinalCode (v j)
      exact ordinalCode_injective.eq_iff.symm
  case plus i j k =>
      change v i + v j = v k ↔ sat (coded v) (addF i j k)
      exact (plus_sat v i j k).symm
  case times i j k =>
      change v i * v j = v k ↔ sat (coded v) (mulF i j k)
      exact (times_sat v i j k).symm
  case neg a ih =>
      change (¬ holds a v) ↔ ¬ sat (coded v) (transArith a)
      exact not_congr (ih v)
  case disj a b iha ihb =>
      change (holds a v ∨ holds b v) ↔
        (sat (coded v) (transArith a) ∨ sat (coded v) (transArith b))
      exact or_congr (iha v) (ihb v)
  case someNat i a ih =>
      simp only [transArith, holds]
      rw [guard_sat]
      exact exists_congr fun n => ih (Function.update v i n)

lemma transArith_pure (a : Formula) : pureHF (transArith a) = true := by
  induction a
  case numeral i n => simpa [transArith] using num_pure i n
  case equal i j => simp [transArith, pureHF, variableOnly]
  case plus i j k => simpa [transArith] using add_pure i j k
  case times i j k => simpa [transArith] using mul_pure i j k
  case neg a ih => simpa [transArith, pureHF] using ih
  case disj a b iha ihb =>
      simp [transArith, pureHF, iha, ihb]
  case someNat i a ih =>
      simp [transArith, both, pureHF, domain_pure, ih]

/-- All variable indices occurring in a set formula, bound or free. -/
def termVars : HTerm → Finset ℕ
  | .var i => {i}
  | .const _ => ∅

def allVars : SetFormula → Finset ℕ
  | SetFormula.equal s t => termVars s ∪ termVars t
  | SetFormula.mem s t => termVars s ∪ termVars t
  | SetFormula.neg a => allVars a
  | SetFormula.disj a b => allVars a ∪ allVars b
  | SetFormula.some i a => insert i (allVars a)

/-- A chosen arithmetic formula for Ackermann bit membership. -/
noncomputable def bitF (i j : ℕ) : Formula :=
  Classical.choose bitArithmetic i j

lemma bitF_iff (i j : ℕ) (ρ : ℕ → ℕ) :
    holds (bitF i j) ρ ↔ hfMem (ρ i) (ρ j) :=
  Classical.choose_spec bitArithmetic i j ρ

def trueFormula : Formula := equal 0 0
def falseFormula : Formula := neg (equal 0 0)

/-- Translate an HF term equality. `k` must be fresh for the whole formula. -/
def termEqF (k : ℕ) : HTerm → HTerm → Formula
  | .var i, .var j => equal i j
  | .var i, .const x => bindConst k x (equal i k)
  | .const x, .var j => bindConst k x (equal k j)
  | .const x, .const y =>
      if x = y then trueFormula else falseFormula

/-- Translate an HF membership atom. -/
noncomputable def termMemF (k : ℕ) : HTerm → HTerm → Formula
  | .var i, .var j => bitF i j
  | .var i, .const x => bindConst k x (bitF i k)
  | .const x, .var j => bindConst k x (bitF k j)
  | .const x, .const y =>
      if hfMem x y then trueFormula else falseFormula

/-- Translate a membership formula to arithmetic, using `k` for constants. -/
noncomputable def transSetAt (k : ℕ) : SetFormula → Formula
  | SetFormula.equal s t => termEqF k s t
  | SetFormula.mem s t => termMemF k s t
  | SetFormula.neg a => neg (transSetAt k a)
  | SetFormula.disj a b => disj (transSetAt k a) (transSetAt k b)
  | SetFormula.some i a => someNat i (transSetAt k a)

lemma holds_termEqF (k : ℕ) (s t : HTerm) (ρ : ℕ → ℕ)
    (hk : ∀ i ∈ termVars s ∪ termVars t, k ≠ i) :
    holds (termEqF k s t) ρ ↔ evalTerm ρ s = evalTerm ρ t := by
  cases s with
  | var i =>
      cases t with
      | var j => simp [termEqF, evalTerm, holds]
      | const x =>
          have hki : i ≠ k := Ne.symm (hk i (by simp [termVars]))
          simp [termEqF, evalTerm, holds_bindConst, holds, Function.update, hki]
  | const x =>
      cases t with
      | var j =>
          have hkj : j ≠ k := Ne.symm (hk j (by simp [termVars]))
          simp [termEqF, evalTerm, holds_bindConst, holds, Function.update, hkj]
      | const y =>
          by_cases hxy : x = y
          · subst y
            simp [termEqF, evalTerm, trueFormula, holds]
          · simp [termEqF, evalTerm, falseFormula, holds, hxy]

lemma holds_termMemF (k : ℕ) (s t : HTerm) (ρ : ℕ → ℕ)
    (hk : ∀ i ∈ termVars s ∪ termVars t, k ≠ i) :
    holds (termMemF k s t) ρ ↔ hfMem (evalTerm ρ s) (evalTerm ρ t) := by
  cases s with
  | var i =>
      cases t with
      | var j => exact bitF_iff i j ρ
      | const x =>
          have hki : i ≠ k := Ne.symm (hk i (by simp [termVars]))
          simp [termMemF, evalTerm, holds_bindConst, Function.update, hki,
            bitF_iff]
  | const x =>
      cases t with
      | var j =>
          have hkj : j ≠ k := Ne.symm (hk j (by simp [termVars]))
          simp [termMemF, evalTerm, holds_bindConst, Function.update, hkj,
            bitF_iff]
      | const y =>
          by_cases hxy : hfMem x y
          · simp [termMemF, evalTerm, trueFormula, holds, hxy]
          · simp [termMemF, evalTerm, falseFormula, holds, hxy]

lemma holds_transSetAt (k : ℕ) (a : SetFormula) :
    ∀ (ρ : ℕ → ℕ), k ∉ allVars a →
      (holds (transSetAt k a) ρ ↔ sat ρ a) := by
  induction a
  case equal s t =>
      intro ρ hk
      change holds (termEqF k s t) ρ ↔ evalTerm ρ s = evalTerm ρ t
      apply holds_termEqF
      intro i hi heq
      subst i
      exact hk (by simpa [allVars] using hi)
  case mem s t =>
      intro ρ hk
      change holds (termMemF k s t) ρ ↔ hfMem (evalTerm ρ s) (evalTerm ρ t)
      apply holds_termMemF
      intro i hi heq
      subst i
      exact hk (by simpa [allVars] using hi)
  case neg a ih =>
      intro ρ hk
      change (¬ holds (transSetAt k a) ρ) ↔ ¬ sat ρ a
      exact not_congr (ih ρ hk)
  case disj a b iha ihb =>
      intro ρ hk
      have hka : k ∉ allVars a := by
        intro h
        exact hk (by simp [allVars, h])
      have hkb : k ∉ allVars b := by
        intro h
        exact hk (by simp [allVars, h])
      change (holds (transSetAt k a) ρ ∨ holds (transSetAt k b) ρ) ↔
        (sat ρ a ∨ sat ρ b)
      exact or_congr (iha ρ hka) (ihb ρ hkb)
  case some i a ih =>
      intro ρ hk
      have hka : k ∉ allVars a := by
        intro h
        exact hk (by simp [allVars, h])
      change (∃ n, holds (transSetAt k a) (Function.update ρ i n)) ↔
        ∃ x, sat (Function.update ρ i x) a
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (Function.update ρ i n) hka).mp hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih (Function.update ρ i n) hka).mpr hn⟩

/-- Arithmetic translation of a membership formula with HF parameters. -/
noncomputable def transSet (a : SetFormula) : Formula :=
  transSetAt (freshVar (allVars a)) a

lemma holds_transSet (a : SetFormula) (ρ : ℕ → ℕ) :
    holds (transSet a) ρ ↔ sat ρ a := by
  apply holds_transSetAt
  exact freshVar_not_mem _

/-- Arithmetically definable index sets in the diagonal convention. -/
def arithmeticSets : Set (Set ℕ) :=
  {A | ∃ a : Formula, ∀ n, n ∈ A ↔ holds a (fun _ => n)}

/-- The real section at `ω+1`: membership definitions over HF with HF
parameters and ordinal-coded natural input. -/
def realSection : Set (Set ℕ) :=
  {A | ∃ φ : SetFormula, ∀ n, n ∈ A ↔ sat (fun _ => ordinalCode n) φ}

abbrev H : Set (Set ℕ) := arithmeticSets
abbrev Sω1 : Set (Set ℕ) := realSection

lemma realSection_subset_H {A : Set ℕ} (hA : A ∈ realSection) : A ∈ H := by
  rcases hA with ⟨φ, hφ⟩
  let ψ := transSet φ
  refine ⟨codeInput ψ, fun n => ?_⟩
  rw [hφ n, ← holds_transSet φ]
  exact (holds_codeInput ψ (fun _ => n)).symm

lemma H_subset_realSection {A : Set ℕ} (hA : A ∈ H) : A ∈ realSection := by
  rcases hA with ⟨a, ha⟩
  refine ⟨transArith a, fun n => ?_⟩
  rw [ha n]
  have h := holds_transArith a (fun _ => n)
  change holds a (fun _ => n) ↔
    sat (fun i => ordinalCode ((fun _ => n) i)) (transArith a) at h
  exact h

/-- The first constructibility milestone for index sets. -/
theorem Sω1_eq_H : Sω1 = H := by
  apply Set.Subset.antisymm
  · intro A hA
    exact realSection_subset_H hA
  · intro A hA
    exact H_subset_realSection hA

end FVLT.PrimeBoundary.Hierarchy.Constructible