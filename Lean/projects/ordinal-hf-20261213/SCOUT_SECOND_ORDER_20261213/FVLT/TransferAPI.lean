import FVLT.StageSemantics

/-! General satisfaction-transfer API and non-diagonal input coding. -/
namespace FVLT.PrimeBoundary.Hierarchy.Constructible

open FVLT.PrimeBoundary.Hierarchy.Arith
open Formula
open SetFormula
open FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline

set_option linter.style.haveILetI false

/-- Replace free variable `i` by the ordinal code of its value. -/
noncomputable def codeVar (i : ℕ) (a : Formula) : Formula :=
  let z := freshVar (insert i (freeVars a))
  someNat z (conjunction (ordGraphAt i z)
    (someNat i (conjunction (equal i z) a)))

lemma holds_codeVar (i : ℕ) (a : Formula) (v : ℕ → ℕ) :
    holds (codeVar i a) v ↔
      holds a (Function.update v i (ordinalCode (v i))) := by
  let z := freshVar (insert i (freeVars a))
  have hzi_lt : i < z := lt_freshVar (Finset.mem_insert_self i _)
  have hzi : z ≠ i := by omega
  have hzi' : i ≠ z := Ne.symm hzi
  have hznot : z ∉ insert i (freeVars a) := freshVar_not_mem _
  have hzfree : z ∉ freeVars a := by
    intro h
    exact hznot (Finset.mem_insert_of_mem h)
  simp only [codeVar, holds, holds_conjunction]
  change (∃ n, holds (ordGraphAt i z) (Function.update v z n) ∧
      ∃ m, (Function.update (Function.update v z n) i m) i =
          (Function.update (Function.update v z n) i m) z ∧
        holds a (Function.update (Function.update v z n) i m)) ↔ _
  constructor
  · rintro ⟨n, hno, m, hmeq, ha⟩
    have hnv : n = ordinalCode (v i) := by
      have h' := (ordGraphAt_iff i z (Function.update v z n)).mp hno
      simpa [Function.update, hzi'] using h'
    subst n
    have hmv : m = ordinalCode (v i) := by
      simpa [Function.update, hzi] using hmeq
    subst m
    apply (holds_eq_of_freeVars (a := a)
      (v := Function.update (Function.update v z (ordinalCode (v i))) i
        (ordinalCode (v i)))
      (w := Function.update v i (ordinalCode (v i))) ?_).mp ha
    intro j hj
    by_cases hji : j = i
    · subst j
      simp [Function.update]
    · have hjz : j ≠ z := by
        intro e
        subst j
        exact hzfree hj
      simp [Function.update, hji, hjz]
  · intro h
    refine ⟨ordinalCode (v i), ?_, ordinalCode (v i), ?_, ?_⟩
    · apply (ordGraphAt_iff i z _).mpr
      simp only [Function.update_self]
      rw [Function.update_of_ne hzi']
    · simp [Function.update, hzi]
    · apply (holds_eq_of_freeVars (a := a)
        (v := Function.update v i (ordinalCode (v i)))
        (w := Function.update (Function.update v z (ordinalCode (v i))) i
          (ordinalCode (v i))) ?_).mp h
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [Function.update]
      · have hjz : j ≠ z := by
          intro e
          subst j
          exact hzfree hj
        simp [Function.update, hji, hjz]

lemma holds_codeVar_codeVar (i j : ℕ) (hij : i ≠ j) (a : Formula)
    (v : ℕ → ℕ) :
    holds (codeVar j (codeVar i a)) v ↔
      holds a (Function.update (Function.update v i (ordinalCode (v i)))
        j (ordinalCode (v j))) := by
  rw [holds_codeVar, holds_codeVar]
  simp [Function.update, hij, Function.update_comm hij]

/-- General valuation form of the arithmetic-to-membership transfer. -/
theorem transArith_correct (a : Formula) (v : ℕ → ℕ) :
    holds a v ↔ sat (coded v) (transArith a) :=
  holds_transArith a v

/-- General valuation form of the membership-to-arithmetic transfer. -/
theorem transSet_correct (a : SetFormula) (ρ : ℕ → ℕ) :
    holds (transSet a) ρ ↔ sat ρ a :=
  holds_transSet a ρ

end FVLT.PrimeBoundary.Hierarchy.Constructible