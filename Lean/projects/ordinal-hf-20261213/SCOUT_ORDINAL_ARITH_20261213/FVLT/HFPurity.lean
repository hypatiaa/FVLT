import FVLT.HFArithmetic
namespace FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
open SetFormula

/-- Structural check that no HF parameters occur. -/
def variableOnly : HTerm → Bool
  | .var _ => true
  | .const _ => false

def pureHF : SetFormula → Bool
  | .mem a b | .equal a b => variableOnly a && variableOnly b
  | .neg p | .some _ p => pureHF p
  | .disj p q => pureHF p && pureHF q

theorem domain_pure (i : ℕ) : pureHF (ordF i) = true := by rfl
theorem add_pure (i j k : ℕ) : pureHF (addF i j k) = true := by rfl
theorem mul_pure (i j k : ℕ) : pureHF (mulF i j k) = true := by rfl
theorem num_pure (i n : ℕ) : pureHF (numF i n) = true := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (pureHF (numF (i+1) n) && true) = true
    rw [ih]; rfl

example (v : ℕ → ℕ) : sat (coded v) (addF 0 0 0) ↔ v 0 = 0 := by
  rw [plus_sat]; omega
example (v : ℕ → ℕ) (h : v 1 = 0) : sat (coded v) (mulF 0 1 1) := by
  rw [times_sat, h, Nat.mul_zero]
example (v : ℕ → ℕ) : sat (coded v) (mulF 1 0 1) ↔ v 1 * v 0 = v 1 := times_sat _ _ _ _
example (v : ℕ → ℕ) (h : v 0 = 2) (e : v 1 = 4) :
    sat (coded v) (mulF 0 0 1) ∧ sat (coded v) (addF 0 0 1) := by
  rw [times_sat, plus_sat, h, e]; decide

#print axioms domain_pure
#print axioms add_pure
#print axioms mul_pure
#print axioms num_pure
end FVLT.PrimeBoundary.Hierarchy.Constructible.Discipline
