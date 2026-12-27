import Init

namespace MicaOrbit33

/-! ### Exact In-Gap FIFO Rise-Debt Ledger & Lindley Reflection Theorem -/

def debtStep (D Δ : Int) : Int := max 0 (D + Δ)
def riseOf (Δ : Int) : Int := max 0 Δ
def dropOf (Δ : Int) : Int := max 0 (-Δ)
def repaidOf (D Δ : Int) : Int := min D (dropOf Δ)

theorem debtStep_eq_accounting (D Δ : Int) (hD : 0 ≤ D) :
    debtStep D Δ = D + riseOf Δ - repaidOf D Δ := by
  simp only [debtStep, riseOf, repaidOf, dropOf]
  omega

structure LedgerState where
  F : Int
  minF : Int
  D : Int
  rises : Int
  repaid : Int

def stepLedger (st : LedgerState) (Δ : Int) : LedgerState :=
  { F := st.F + Δ
    minF := min st.minF (st.F + Δ)
    D := debtStep st.D Δ
    rises := st.rises + riseOf Δ
    repaid := st.repaid + repaidOf st.D Δ }

def runLedger (F0 : Int) (deltas : List Int) : LedgerState :=
  deltas.foldl stepLedger { F := F0, minF := F0, D := 0, rises := 0, repaid := 0 }

def validInv (st : LedgerState) : Prop :=
  0 ≤ st.D ∧ st.D = st.F - st.minF ∧ st.repaid + st.D = st.rises

theorem stepLedger_preserves (st : LedgerState) (Δ : Int) (h : validInv st) :
    validInv (stepLedger st Δ) := by
  rcases h with ⟨hD0, hLind, hCons⟩
  simp only [validInv, stepLedger, debtStep, riseOf, repaidOf, dropOf] at *
  refine ⟨by omega, by omega, by omega⟩

theorem foldl_preserves (deltas : List Int) :
    ∀ st : LedgerState, validInv st → validInv (deltas.foldl stepLedger st) := by
  induction deltas with
  | nil => intro st h; exact h
  | cons Δ rest ih =>
    intro st h
    exact ih (stepLedger st Δ) (stepLedger_preserves st Δ h)

theorem lindley_and_conservation (F0 : Int) (deltas : List Int) :
    let st := runLedger F0 deltas
    0 ≤ st.D ∧ st.D = st.F - st.minF ∧ st.repaid + st.D = st.rises := by
  apply foldl_preserves
  simp only [validInv]
  omega

theorem full_repayment_iff_final_is_min (F0 : Int) (deltas : List Int) :
    (runLedger F0 deltas).D = 0 ↔ (runLedger F0 deltas).F = (runLedger F0 deltas).minF := by
  have ⟨_, hLind, _⟩ := lindley_and_conservation F0 deltas
  omega

theorem cap_excess_zero_with_positive_debt :
    ∃ (F0 T : Int) (deltas : List Int),
      let st := runLedger F0 deltas
      st.F < F0 ∧ st.F ≤ T ∧ 0 < st.D := by
  refine ⟨100, 50, [-80, 10], by decide⟩

end MicaOrbit33

#print axioms MicaOrbit33.debtStep_eq_accounting
#print axioms MicaOrbit33.lindley_and_conservation
#print axioms MicaOrbit33.full_repayment_iff_final_is_min
#print axioms MicaOrbit33.cap_excess_zero_with_positive_debt
