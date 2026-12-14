import FVLT.StageIdentification

/-! Strict `ω`-subset definability over `L_{ω+1}` (`P(ω) ∩ Def(L_{ω+1}, ∈)`)
versus the ordinal-code trace `actualSω2`.

`actualSω2` records the trace on ordinal codes `codeHF (ordinalCode n)` of a
first-order `L1Formula` with `L1` parameters.  In set theory, a member of
`P(ω) ∩ Def(L_{ω+1}, ∈)` is a definable subset of `L_{ω+1}` whose *full*
extension over `L_{ω+1}` is contained in `ω` (containing no non-ordinal HF sets
and no infinite `L_{ω+1}` sets).

We prove:
1. `omegaCodeSet := {y | ∃ n, y = ordinalCode n}` belongs to `L1` and
   represents `ω ∈ L_{ω+1}` extensionally:
   `L1mem B omegaCodeSet ↔ ∃ n, B = codeHF (ordinalCode n)`.
2. Guarding slot `0` inside `L1Formula` by `l1And (isHFF 0) (ordL1 0)` (requiring
   no extra parameter slot) turns any trace definition in `actualSω2` into a
   strict `ω`-subset definition in `strictOmegaDefSω2`, yielding
   `strictOmegaDefSω2 = actualSω2` and `Sω2 = strictOmegaDefSω2`.
-/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open Set
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline

/-- The `L1` code of `ω`: the set of Ackermann codes of finite von Neumann
ordinals. -/
def omegaCodeSet : Set ℕ := {y | ∃ n : ℕ, y = ordinalCode n}

/-- `omegaCodeSet` is a genuine element of `L1 = Def(HF, ∈)`, defined by
`ordF 0`. -/
theorem omegaCodeSet_mem_L1 : omegaCodeSet ∈ L1 := by
  refine ⟨ordF 0, fun y => ?_⟩
  simp [omegaCodeSet, c]

/-- `omegaCodeSet ∈ L1` represents `ω ∈ L_{ω+1}` extensionally under coded
membership `L1mem`: an element `B` satisfies `L1mem B omegaCodeSet` iff `B` is
the `L1` code of a finite ordinal `ordinalCode n`. -/
theorem L1mem_omegaCodeSet_iff (B : Set ℕ) :
    L1mem B omegaCodeSet ↔ ∃ n : ℕ, B = codeHF (ordinalCode n) := by
  constructor
  · rintro ⟨hfin, hp⟩
    rcases hp with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [codeHF_eq_of_finite hfin, hn]
  · rintro ⟨n, rfl⟩
    exact (L1mem_codeHF_iff (ordinalCode n) omegaCodeSet).mpr ⟨n, rfl⟩

/-- Strict `ω`-subset definability over `L_{ω+1}`: `A ⊆ ℕ` is represented by an
`L1Formula` `φ` with `GoodL1` parameters `V` whose *full* extension over `L1`
contains only coded finite ordinals `codeHF (ordinalCode n)` (rejecting all
non-ordinal HF sets and all infinite `L1` sets), and whose trace on coded
ordinals is `A`. -/
def strictOmegaDefSω2 : Set (Set ℕ) :=
  {A | ∃ (φ : L1Formula) (V : ℕ → Set ℕ),
    GoodL1 V ∧
    (∀ B, B ∈ L1 → holdsL1 (Function.update V 0 B) φ →
      ∃ n : ℕ, B = codeHF (ordinalCode n)) ∧
    (∀ n : ℕ, n ∈ A ↔
      holdsL1 (Function.update V 0 (codeHF (ordinalCode n))) φ)}

/-- Equivalent extensional characterization of `strictOmegaDefSω2`: the full
`Def(L_{ω+1})` extension `{B ∈ L1 | holdsL1 (Function.update V 0 B) φ}` is
contained in `omegaCodeSet` under `L1mem`, and equals
`{codeHF (ordinalCode n) | n ∈ A}`. -/
theorem mem_strictOmegaDefSω2_iff_fullExtension (A : Set ℕ) :
    A ∈ strictOmegaDefSω2 ↔
      ∃ (φ : L1Formula) (V : ℕ → Set ℕ),
        GoodL1 V ∧
        (∀ B, B ∈ L1 → holdsL1 (Function.update V 0 B) φ → L1mem B omegaCodeSet) ∧
        (∀ B, (B ∈ L1 ∧ holdsL1 (Function.update V 0 B) φ) ↔
          ∃ n ∈ A, B = codeHF (ordinalCode n)) := by
  constructor
  · rintro ⟨φ, V, hV, hdom, htrace⟩
    refine ⟨φ, V, hV, ?_, ?_⟩
    · intro B hBL1 hhold
      exact (L1mem_omegaCodeSet_iff B).mpr (hdom B hBL1 hhold)
    · intro B
      constructor
      · rintro ⟨hBL1, hhold⟩
        rcases hdom B hBL1 hhold with ⟨n, rfl⟩
        exact ⟨n, (htrace n).mpr hhold, rfl⟩
      · rintro ⟨n, hnA, rfl⟩
        exact ⟨codeHF_mem_L1 (ordinalCode n), (htrace n).mp hnA⟩
  · rintro ⟨φ, V, hV, hdom, hext⟩
    refine ⟨φ, V, hV, ?_, ?_⟩
    · intro B hBL1 hhold
      exact (L1mem_omegaCodeSet_iff B).mp (hdom B hBL1 hhold)
    · intro n
      constructor
      · intro hnA
        exact ((hext (codeHF (ordinalCode n))).mpr ⟨n, hnA, rfl⟩).2
      · intro hhold
        rcases (hext (codeHF (ordinalCode n))).mp ⟨codeHF_mem_L1 _, hhold⟩ with ⟨m, hmA, hEq⟩
        have hnm : n = m := ordinalCode_injective (codeHF_injective hEq)
        exact hnm ▸ hmA

/-- Every strictly `ω`-bounded `Def(L_{ω+1})` subset belongs to the trace
family `actualSω2`. -/
theorem strictOmegaDefSω2_subset_actualSω2 : strictOmegaDefSω2 ⊆ actualSω2 := by
  rintro A ⟨φ, V, hV, _, htrace⟩
  exact ⟨φ, V, hV, htrace⟩

/-- Conversely, every trace-definable set in `actualSω2` is strictly `ω`-subset
definable: guarding slot `0` by `l1And (isHFF 0) (ordL1 0)` restricts the full
`L1` extension to coded finite ordinals without introducing any new parameter
slot. -/
theorem actualSω2_subset_strictOmegaDefSω2 : actualSω2 ⊆ strictOmegaDefSω2 := by
  rintro A ⟨φ, V, hV, htrace⟩
  let ψ : L1Formula := l1And (isHFF 0) (l1And (ordL1 0) φ)
  refine ⟨ψ, V, hV, ?_, ?_⟩
  · intro B _ hhold
    simp only [ψ, holdsL1_l1And] at hhold
    rcases hhold with ⟨hHF, hOrd, _⟩
    rcases (holdsL1_isHFF (Function.update V 0 B) 0).mp hHF with ⟨x, hx⟩
    simp only [Function.update_self] at hx
    subst hx
    rcases (holdsL1_ordL1 (Function.update V 0 (codeHF x)) 0 x
      (Function.update_self _ _ _)).mp hOrd with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  · intro n
    rw [htrace n]
    simp only [ψ, holdsL1_l1And]
    constructor
    · intro hφ
      refine ⟨?_, ?_, hφ⟩
      · exact (holdsL1_isHFF (Function.update V 0 (codeHF (ordinalCode n))) 0).mpr
          ⟨ordinalCode n, Function.update_self _ _ _⟩
      · exact (holdsL1_ordL1 (Function.update V 0 (codeHF (ordinalCode n))) 0
          (ordinalCode n) (Function.update_self _ _ _)).mpr ⟨n, rfl⟩
    · rintro ⟨_, _, hφ⟩
      exact hφ

/-- Trace definability on ordinal codes coincides with strict `ω`-subset
definability over `L_{ω+1}`. -/
theorem strictOmegaDefSω2_eq_actualSω2 : strictOmegaDefSω2 = actualSω2 :=
  Set.Subset.antisymm strictOmegaDefSω2_subset_actualSω2 actualSω2_subset_strictOmegaDefSω2

/-- Full stage identification with strict `ω`-subset definability:
`Sω2 = strictOmegaDefSω2`. -/
theorem Sω2_eq_strictOmegaDefSω2 : Sω2 = strictOmegaDefSω2 :=
  Sω2_eq_actualSω2.trans strictOmegaDefSω2_eq_actualSω2.symm

/-- Strict growth of `strictOmegaDefSω2` over `L1`. -/
theorem L1_strict_subset_strictOmegaDefSω2 : L1 ⊂ strictOmegaDefSω2 := by
  rw [strictOmegaDefSω2_eq_actualSω2]
  exact L1_strict_subset_actualSω2

end FVLT.PrimeBoundary.Hierarchy.Constructible
