import FVLT.HierarchyGrowth
import Mathlib.Tactic.DeriveCountable

/-! First-order arithmetic in a relational language. Every free variable
starts at the same input. Levels bound quantifier nesting, not alternation. -/
open Set MeasureTheory
open scoped Cardinal
namespace FVLT.PrimeBoundary.Hierarchy.Arith

inductive Formula
  | numeral (i n : ℕ)
  | equal (i j : ℕ)
  | plus (i j k : ℕ)
  | times (i j k : ℕ)
  | neg (a : Formula)
  | disj (a b : Formula)
  | someNat (i : ℕ) (a : Formula)
  deriving Countable

open Formula

def holds : Formula → (ℕ → ℕ) → Prop
  | numeral i n, v => v i = n
  | equal i j, v => v i = v j
  | plus i j k, v => v i + v j = v k
  | times i j k, v => v i * v j = v k
  | neg a, v => ¬ holds a v
  | disj a b, v => holds a v ∨ holds b v
  | someNat i a, v => ∃ n, holds a (Function.update v i n)

def depth : Formula → ℕ
  | neg a => depth a
  | disj a b => max (depth a) (depth b)
  | someNat _ a => depth a + 1
  | _ => 0

variable (e : ℕ ≃ Nat.Primes)
def meaning (a : Formula) : Selection := {p | holds a (fun _ => e.symm p)}
def level (n : ℕ) : Family := {A | ∃ a, depth a ≤ n ∧ meaning e a = A}

theorem algebra (n : ℕ) : IsSetAlgebra (level e n) where
  empty_mem := by
    refine ⟨neg (equal 0 0), Nat.zero_le _, ?_⟩
    ext p
    simp [meaning, holds]
  compl_mem := by
    rintro _ ⟨a,h,rfl⟩
    exact ⟨neg a,h,rfl⟩
  union_mem := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨disj a b,max_le ha hb,rfl⟩

theorem base (n : ℕ) : finiteSelections ⊆ level e n := by
  intro A h
  change A.Finite at h
  induction A, h using Set.Finite.induction_on with
  | empty => exact (algebra e n).empty_mem
  | @insert p A _ _ ih =>
    have hp : {p} ∈ level e n := by
      refine ⟨numeral 0 (e.symm p), Nat.zero_le _, ?_⟩
      ext q
      simp [meaning, holds]
    rw [← singleton_union]
    exact (algebra e n).union_mem hp ih

def arithmetic : Tower ℕ where
  level := level e
  mono := by
    intro i j h A hA
    obtain ⟨a,ha,rfl⟩ := hA
    exact ⟨a,ha.trans h,rfl⟩
  base := base e
  algebra := algebra e

theorem all_formulas : (arithmetic e).total = range (meaning e) := by
  ext A
  rw [Tower.total, mem_iUnion]
  constructor
  · rintro ⟨_,a,_,rfl⟩
    exact mem_range_self _
  · rintro ⟨a,rfl⟩
    exact ⟨depth a,a,le_rfl,rfl⟩

theorem countable_level (i : ℕ) : ((arithmetic e).level i).Countable :=
  (countable_range (meaning e)).mono ((arithmetic e).into_total i |>.trans (all_formulas e).subset)

theorem size_level (i : ℕ) : #(level e i) = ℵ₀ :=
  le_antisymm (Cardinal.le_aleph0_iff_set_countable.mpr (countable_level e i))
    (finiteSelections_card.ge.trans (Cardinal.mk_le_mk_of_subset (base e i)))

theorem size_total : #((arithmetic e).total) = ℵ₀ :=
  (arithmetic e).countable_total (countable_level e)

theorem omits_limit : ¬ KeepsChainLimits (asPoints (arithmetic e).total) :=
  (arithmetic e).countable_escape (countable_level e)

theorem zero_formula (a : Formula) (h : depth a ≤ 0) : meaning e a ∈ finiteCofinite := by
  induction a with
  | numeral i n =>
    left
    exact (finite_singleton (e n)).subset fun p hp => by
      change e.symm p = n at hp
      exact e.symm_apply_eq.mp hp
  | equal i j =>
    right
    exact finite_empty.subset fun _ hp => (hp rfl).elim
  | plus i j k =>
    left
    refine (finite_singleton (e 0)).subset ?_
    intro p hp
    change e.symm p + e.symm p = e.symm p at hp
    exact e.symm_apply_eq.mp (by omega)
  | times i j k =>
    left
    refine ((finite_singleton (e 1)).insert (e 0)).subset ?_
    intro p hp
    change e.symm p * e.symm p = e.symm p at hp
    by_cases hz : e.symm p = 0
    · exact Or.inl (e.symm_apply_eq.mp hz)
    · exact Or.inr (e.symm_apply_eq.mp (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hz) (hp.trans (Nat.mul_one _).symm)))
  | neg a ih => exact finiteCofinite_algebra.compl_mem (ih h)
  | disj a b ia ib =>
    have hh := max_le_iff.mp (show max (depth a) (depth b) ≤ 0 from h)
    exact finiteCofinite_algebra.union_mem (ia hh.1) (ib hh.2)
  | someNat i a _ => simp [depth] at h

theorem zero_level : level e 0 = finiteCofinite := by
  apply Subset.antisymm
  · rintro _ ⟨a,h,rfl⟩
    exact zero_formula e a h
  · rw [← finite_boolean_closure]
    exact (algebra e 0).generateSetAlgebra_subset (base e 0)

def evenIndex : Selection := range (fun n : ℕ => e (n+n))

theorem even_at_one : evenIndex e ∈ level e 1 := by
  refine ⟨someNat 1 (plus 1 1 0),le_rfl,?_⟩
  ext p
  simp [meaning, holds, evenIndex, Function.update, Equiv.eq_symm_apply]

theorem even_not_zero : evenIndex e ∉ level e 0 := by
  rw [zero_level]
  have hi : (evenIndex e).Infinite :=
    infinite_range_of_injective fun i j he => by have := e.injective he; omega
  have hj : (evenIndex e)ᶜ.Infinite := by
    have hin : Function.Injective (fun n : ℕ => e (n+n+1)) := by
      intro i j he
      have := e.injective he
      omega
    apply (infinite_range_of_injective hin).mono
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    have := e.injective hj
    omega
  exact fun h => Or.elim h hi hj

theorem first_strict : level e 0 ⊂ level e 1 :=
  ⟨(arithmetic e).mono (Nat.zero_le 1),fun back => even_not_zero e (back (even_at_one e))⟩

def anti (f : ℕ → Formula) : Selection := {p | p ∉ meaning e (f (e.symm p))}

theorem anti_omitted (f : ℕ → Formula) (hf : Function.Surjective f) :
    anti e f ∉ (arithmetic e).total := by
  rw [all_formulas]
  rintro ⟨a,ha⟩
  obtain ⟨n,rfl⟩ := hf a
  have h : e n ∈ meaning e (f n) ↔ e n ∉ meaning e (f n) := by
    conv => lhs; rw [ha]
    simp only [anti,mem_ofPred_eq,Equiv.symm_apply_apply]
  exact iff_not_self h

end FVLT.PrimeBoundary.Hierarchy.Arith
