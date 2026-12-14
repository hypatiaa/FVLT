import FVLT.StageIdentification

namespace FVLT.PrimeBoundary.Hierarchy.Constructible.FormulaAudit

open Discipline Bridge

def freeL1 : L1Formula → Finset ℕ
  | .mem i j | .eq i j => {i, j}
  | .neg p => freeL1 p
  | .disj p q => freeL1 p ∪ freeL1 q
  | .some i p => (freeL1 p).erase i

def freeReal : S2Formula → Finset ℕ
  | .atom _ => ∅
  | .mem _ i => {i}
  | .neg p | .someNat _ p => freeReal p
  | .disj p q => freeReal p ∪ freeReal q
  | .someReal i p => (freeReal p).erase i

theorem reverseSupport (p : L1Formula) :
    freeReal (l1ToS2 p) = freeL1 p := by
  induction p with
  | mem i j | eq i j =>
    ext k
    simp [l1ToS2, l1MemS2, l1CodeEqS2, l1RealEqS2, Coding.s2Both,
      Coding.s2AllNat, Coding.s2Iff, Coding.s2Impl, freeReal, freeL1] <;> tauto
  | neg _ ih | some _ _ ih => simp [l1ToS2, freeReal, freeL1, ih]
  | disj _ _ ih jh => simp [l1ToS2, freeReal, freeL1, ih, jh]

theorem liftSupport (p : SetFormula) (hp : pureHF p = true) :
    freeL1 (liftHF p) = freeVarsHF p := by
  induction p with
  | equal s t | mem s t =>
    cases s <;> cases t <;>
      simp [pureHF, variableOnly, liftHF, freeL1, freeVarsHF, termVars] at *
  | neg _ ih => exact ih hp
  | disj _ _ ih jh =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp hp
    simp [liftHF, freeL1, freeVarsHF, ih ha, jh hb]
  | some i p ih =>
    ext k
    simp [liftHF, freeL1, freeVarsHF, isHFF, l1And, ih hp]
    grind

theorem slots (i j : ℕ) :
    natSlot i ≠ 0 ∧ realSlot j ≠ 0 ∧ natSlot i ≠ realSlot j :=
  ⟨natSlot_ne_zero i, realSlot_ne_zero j, natSlot_ne_realSlot i j⟩

#print axioms reverseSupport
#print axioms liftSupport
#print axioms slots

end FVLT.PrimeBoundary.Hierarchy.Constructible.FormulaAudit
