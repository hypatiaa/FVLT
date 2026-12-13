import FVLT.ArithmeticSelections
import Mathlib.Combinatorics.Colex

/-! Initial infrastructure for the hereditarily finite level of the
constructible hierarchy. This file does not yet identify the real section
with the arithmetical sets. -/
open Set MeasureTheory
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open Formula
open scoped Classical symmDiff

set_option linter.style.haveILetI false

/-- Ackermann codes for hereditarily finite sets. -/
abbrev HFCode := ℕ

/-- Membership in the Ackermann model of hereditarily finite sets. -/
def hfMem (m n : HFCode) : Prop := m ∈ Finset.equivBitIndices n

lemma hfMem_iff_testBit (m n : HFCode) : hfMem m n ↔ n.testBit m := by
  simp [hfMem, Finset.equivBitIndices, Nat.mem_bitIndices]

lemma hfMem_lt {m n : HFCode} (h : hfMem m n) : m < n := by
  have h2 : 2 ^ m ≤ n := by
    apply Nat.two_pow_le_of_mem_bitIndices
    simpa [hfMem, Finset.equivBitIndices] using h
  by_contra hmn
  have hnm : n ≤ m := Nat.le_of_not_gt hmn
  have hp : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hnm
  exact (Nat.not_lt_of_ge (hp.trans h2)) Nat.lt_two_pow_self

lemma hf_ext {a b : HFCode} (h : ∀ m, hfMem m a ↔ hfMem m b) : a = b := by
  apply Finset.equivBitIndices.injective
  ext m
  exact h m

lemma hfMem_irrefl (n : HFCode) : ¬ hfMem n n :=
  fun h => (Nat.lt_irrefl n) (hfMem_lt h)

lemma hfMem_wf : WellFounded hfMem := by
  refine ⟨fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      exact Acc.intro n (fun m hm => ih m (hfMem_lt hm))

lemma hfMem_zero (m : HFCode) : ¬ hfMem m 0 := by
  simp [hfMem_iff_testBit]

/-- The Ackermann codes of the finite von Neumann ordinals. -/
def ordinalCode : ℕ → HFCode
  | 0 => 0
  | n + 1 => ordinalCode n + 2 ^ (ordinalCode n)

/-- Terms in the language of set theory with parameters from the hereditarily
finite universe. -/
inductive HTerm
  | var (i : ℕ)
  | const (x : HFCode)

/-- First-order membership formulas with parameters. -/
inductive SetFormula
  | equal (s t : HTerm)
  | mem (s t : HTerm)
  | neg (a : SetFormula)
  | disj (a b : SetFormula)
  | some (i : ℕ) (a : SetFormula)

namespace SetFormula

def evalTerm (ρ : ℕ → HFCode) : HTerm → HFCode
  | .var i => ρ i
  | .const x => x

def sat (ρ : ℕ → HFCode) : SetFormula → Prop
  | equal s t => evalTerm ρ s = evalTerm ρ t
  | mem s t => hfMem (evalTerm ρ s) (evalTerm ρ t)
  | neg a => ¬ sat ρ a
  | disj a b => sat ρ a ∨ sat ρ b
  | some i a => ∃ x : HFCode, sat (Function.update ρ i x) a

/-- Subsets of the natural-number copy inside the Ackermann model which are
first-order definable with hereditarily finite parameters. -/
def definableSets : Set (Set ℕ) :=
  {A | ∃ φ : SetFormula, ∀ n, n ∈ A ↔ sat (fun _ => n) φ}

end SetFormula

open SetFormula

/-- Conjunction, defined from negation and disjunction. -/
def conjunction (a b : Formula) : Formula := neg (disj (neg a) (neg b))

lemma holds_conjunction (a b : Formula) (ρ : ℕ → ℕ) :
    holds (conjunction a b) ρ ↔ holds a ρ ∧ holds b ρ := by
  simp [conjunction, holds]

/-- Bind one arithmetic variable to a fixed natural-number parameter. -/
def bindConst (i c : ℕ) (a : Formula) : Formula :=
  someNat i (conjunction (numeral i c) a)

lemma holds_bindConst (i c : ℕ) (a : Formula) (ρ : ℕ → ℕ) :
    holds (bindConst i c a) ρ ↔ holds a (Function.update ρ i c) := by
  simp [bindConst, holds, conjunction, Function.update_self]

/-- The precise arithmetization obligation for Ackermann membership. -/
def BitArithmetic : Prop :=
  ∃ b : ℕ → ℕ → Formula, ∀ i j ρ, holds (b i j) ρ ↔ hfMem (ρ i) (ρ j)

end FVLT.PrimeBoundary.Hierarchy.Constructible