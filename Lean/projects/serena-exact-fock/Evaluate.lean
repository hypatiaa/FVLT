import ExactFock
import Realize

namespace Serena.ExactFock
open Serena.Arithmetic FVLT.VernierPhoton
noncomputable section

/-- Evaluate a formal wheel tag at its complex root of unity. -/
def root {q : ℕ} (j : Fin q) : ℂ :=
  beat 1 1 (fraction j.val q (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt) : ℝ)

def evalRow {q : ℕ} (f : Coeff q) (m n : ℕ) : ℂ :=
  ∑ j : Fin q, (f m n j : ℂ) * root j

theorem evaluate_left {q : ℕ} (a b : Fin q) :
    evalRow (photon a b) 1 0 = root a := by
  unfold evalRow
  simp [left, ← Fin.ext_iff, ite_mul]

theorem evaluate_right {q : ℕ} (a b : Fin q) :
    evalRow (photon a b) 0 1 = root b := by
  unfold evalRow
  simp [right, ← Fin.ext_iff, ite_mul]

theorem root_zero (w : Walk) : root (⟨0,w.positive⟩ : Fin w.wheel) = 1 := by
  have h : (fraction 0 w.wheel w.positive : ℝ) = 0 := by
    rw [Rat.cast_def]
    change ((Int.ofNat (0 / Nat.gcd 0 w.wheel) : ℤ) : ℝ) / _ = 0
    simp
  unfold root
  simp [h, beat]

/-- Evaluate just the degree-one rows at a fixed divisor, with the same
common amplitude as the earlier normalized walker. -/
def embed (w : Walk) (d : Walker.Site) (f : Coeff w.wheel) : Walker.State :=
  let z := (vernierKet 0 w.wheel w.tooth 0).vec 0
  Walker.atSite d (z * evalRow f 1 0) (z * evalRow f 0 1)

theorem agrees (w : Walk) (d : Walker.Site) (h : finish w.start w.steps = d.val.val) :
    embed w d (state w) = realize w d h := by
  have e := read_turn w d h
  rw [realize, Walker.light_phase, relativePhase_vernierKet] at e
  have r : root (tag w) = beat w.wheel w.tooth w.time := e.symm
  unfold embed state
  simp only [evaluate_left, evaluate_right, root_zero, mul_one, r]
  rfl

#print axioms root
#print axioms evalRow
#print axioms embed
#print axioms agrees
end
end Serena.ExactFock
