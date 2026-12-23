import Init
/- Specification of the guarded custom-vector path, not a verification of
   Python, SQLite, blinding, receipt generation or model independence. -/
namespace FVLT.Jepa
structure Prediction where
  values : List Int
  methodText : String
  assumptions : String
inductive State where
  | masked (source : String)
  | proposed (source : String) (p : Prediction)
  | frozen (source receipt : String) (p : Prediction)
  | revealed (p : Prediction)
def predict : State → Prediction → Option State
  | .masked s, p => some (.proposed s p)
  | _, _ => none
def reveal : State → String → String → Option State
  | .frozen s r p, current, token =>
    if current = s ∧ token = r then some (.revealed p) else none
  | _, _, _ => none
theorem cannotReplace (s r : String) (p q : Prediction) :
    predict (.frozen s r p) q = none ∧ predict (.proposed s p) q = none := by
  exact ⟨rfl,rfl⟩
theorem validReveal (st : State) (s r : String) (p : Prediction) :
    reveal st s r = some (.revealed p) ↔ st = .frozen s r p := by
  cases st <;> simp [reveal]
  grind

structure Row where
  visible : Int
  prediction : Int
  hidden : Int
def score (loss : Int → Nat) (xs : List Row) :=
  (xs.map fun x => loss (x.prediction - x.hidden)).sum
def restore (x : Row) : Row :=
  ⟨x.visible,x.visible+x.prediction,x.visible+x.hidden⟩
theorem residualScore (loss : Int → Nat) (xs : List Row) :
    score loss (xs.map restore) = score loss xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [score,List.map_cons,List.sum_cons] at *
    rw [ih, show (restore x).prediction - (restore x).hidden =
      x.prediction - x.hidden by simp [restore]; omega]
#print axioms cannotReplace
#print axioms validReveal
#print axioms residualScore
end FVLT.Jepa
