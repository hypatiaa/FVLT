import FVLT.FormulaCoding

/-! First comparison between the coded successor `Sω2` and the actual next
constructible stage.  The key distinction is between the ordinal-coded real
section `Sω1` and the raw Ackermann-code section `SetFormula.definableSets`.
The latter is the natural code domain for elements of `L_{ω+1}`. -/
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

/-- The raw Ackermann-code domain of `L_{ω+1}`: definable subsets of HF,
with HF parameters, coded by the Ackermann codes of their elements. -/
def L1 : Set (Set ℕ) := SetFormula.definableSets

lemma L1_subset_Sω1 : L1 ⊆ Sω1 := by
  intro A hA
  rcases hA with ⟨φ, hφ⟩
  rw [Sω1_eq_H]
  refine ⟨transSet φ, fun n => ?_⟩
  rw [hφ n]
  exact (holds_transSet φ (fun _ => n)).symm

/-- The exact raw/ordinal coding obligation.  `L1 ⊆ Sω1` is proved above;
this asserts the converse.  It is not automatic from `Sω1_eq_H`. -/
def RawCodeEquivalence : Prop := Sω1 ⊆ L1

lemma rawCodeEquivalence_iff : RawCodeEquivalence ↔ Sω1 = L1 := by
  constructor
  · intro h
    exact Set.Subset.antisymm h L1_subset_Sω1
  · intro h
    exact h.subset

/-- The L1 code of an HF element: the set of Ackermann codes of its members. -/
def codeHF (x : ℕ) : Set ℕ := {y | hfMem y x}

lemma codeHF_mem_L1 (x : ℕ) : codeHF x ∈ L1 := by
  refine ⟨SetFormula.mem (.var 0) (.const x), fun n => ?_⟩
  simp [codeHF, SetFormula.sat, SetFormula.evalTerm]

lemma codeHF_finite (x : ℕ) : (codeHF x).Finite := by
  have heq : codeHF x = (Finset.equivBitIndices x : Set ℕ) := by
    ext y
    rfl
  rw [heq]
  exact Finset.finite_toSet _

lemma pack_codeHF (x : ℕ) (h : (codeHF x).Finite) :
    pack h.toFinset = x := by
  have heq : h.toFinset = Finset.equivBitIndices x := by
    ext y
    simp [codeHF, Set.Finite.mem_toFinset, hfMem]
  rw [heq]
  exact Equiv.symm_apply_apply _ _

/-- Membership between coded L1 elements.  An L1 element is a set of Ackermann
codes of its members; it is itself an HF element exactly when that set is
finite, and then its code is `pack` of the finite set. -/
def L1mem (B C : Set ℕ) : Prop :=
  ∃ h : B.Finite, pack h.toFinset ∈ C

lemma L1mem_codeHF (x y : ℕ) : L1mem (codeHF x) (codeHF y) ↔ hfMem x y := by
  constructor
  · rintro ⟨h, hp⟩
    rwa [pack_codeHF x h] at hp
  · intro hxy
    have hfin := codeHF_finite x
    refine ⟨hfin, ?_⟩
    rwa [pack_codeHF x hfin]

/-- First-order formulas in the coded language of `L_{ω+1}`. -/
inductive L1Formula
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (φ : L1Formula)
  | disj (φ ψ : L1Formula)
  | some (i : ℕ) (φ : L1Formula)

/-- Parameters for the L1 language must be genuine L1 elements. -/
def GoodL1 (V : ℕ → Set ℕ) : Prop := ∀ i, V i ∈ L1

/-- Satisfaction for the coded `Def(L_{ω+1})` language.  Quantifiers range
over L1 elements; membership is the coded membership above. -/
def holdsL1 (V : ℕ → Set ℕ) : L1Formula → Prop
  | .mem i j => L1mem (V i) (V j)
  | .eq i j => V i = V j
  | .neg φ => ¬ holdsL1 V φ
  | .disj φ ψ => holdsL1 V φ ∨ holdsL1 V ψ
  | .some i φ => ∃ B, B ∈ L1 ∧ holdsL1 (Function.update V i B) φ

/-- The coded real section of the actual next stage:
`P(ω) ∩ Def(L_{ω+1})`, with natural `n` represented by its ordinal code. -/
def actualSω2 : Set (Set ℕ) :=
  {A | ∃ (φ : L1Formula) (V : ℕ → Set ℕ),
    GoodL1 V ∧ ∀ n, n ∈ A ↔
      holdsL1 (Function.update V 0 (codeHF (ordinalCode n))) φ}

/-- The precise comparison obligation between the coded successor and the
actual stage.  It is deliberately not asserted. -/
def StageIdentification : Prop := Sω2 = actualSω2

/-- The first comparison theorem: the actual L1 domain embeds into the real
parameter domain of `Sω2`.  The reverse domain inclusion is exactly
`RawCodeEquivalence`; without it, `Sω2` may quantify over codes that have not
been shown to be L1 elements. -/
theorem actual_domain_subset_coded_domain :
    L1 ⊆ Sω1 := L1_subset_Sω1

/-- Under the raw/ordinal equivalence the two real parameter domains agree. -/
theorem domains_agree_of_rawCodeEquivalence
    (h : RawCodeEquivalence) : Sω1 = L1 :=
  rawCodeEquivalence_iff.mp h

end FVLT.PrimeBoundary.Hierarchy.Constructible