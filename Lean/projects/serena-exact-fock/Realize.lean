import ArithmeticWalk
import Branch
namespace Serena.Arithmetic
open FVLT.VernierPhoton
noncomputable section

theorem cast_turn (w : Walk) :
    (w.turn : ℝ) = (w.residue : ℝ) / w.wheel := by
  rw [Rat.cast_def]
  have hn : (w.turn.den : ℝ) ≠ 0 := by exact_mod_cast w.turn.den_nz
  have hq : (w.wheel : ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  apply (div_eq_div_iff hn hq).mpr
  have h := fraction_exact w.residue w.wheel w.positive
  have e : w.turn.num = (w.turn.num.natAbs : ℤ) := rfl
  rw [e]
  exact_mod_cast h

/-- Translate the endpoint, with the site tied to the actual arithmetic address. -/
def realize (w : Walk) (d : Walker.Site)
    (_h : finish w.start w.steps = d.val.val) : Walker.State :=
  Walker.light d w.wheel w.tooth w.time

theorem read_turn (w : Walk) (d : Walker.Site) (h : finish w.start w.steps = d.val.val) :
    Walker.phase d (realize w d h) = beat 1 1 (w.turn : ℝ) := by
  rw [realize, Walker.light_phase, relativePhase_vernierKet]
  let n := w.time * w.tooth / w.wheel
  have period := (relativePhase_shift_iff 0 (w.turn : ℝ) (by decide : 0 < 1) 1 n).mpr
    (one_dvd _)
  rw [relativePhase_vernierKet, relativePhase_vernierKet] at period
  rw [← period]
  have hq : (w.wheel : ℝ) ≠ 0 := by exact_mod_cast w.positive.ne'
  have eq : (w.residue : ℝ) + w.wheel * (n : ℝ) = (w.time : ℝ) * w.tooth := by
    exact_mod_cast Nat.mod_add_div (w.time * w.tooth) w.wheel
  unfold beat
  rw [cast_turn, eq.symm]
  rw [Nat.cast_one, add_div, mul_div_cancel_left₀ _ hq, mul_one, div_one]

set_option maxRecDepth 4096 in
theorem actual_square (k : ℕ) (b : Bool) :
    Walker.arrive Walker.dwell 35 k 0 b =
      realize (square k b) Walker.a6 (by cases b <;> norm_num [square, finish, Walker.a6]) := by
  rw [Walker.elapsed, zero_add, realize]
  apply congrArg (Walker.light Walker.a6 35 k)
  cases b <;> norm_num [square, Walk.time, ticks]

#print axioms Rat.div
#print axioms Rat.divInt
#print axioms Real.linearOrder
#print axioms Real.pi
#print axioms Complex.exp
#print axioms beat
#print axioms Walker.atSite
#print axioms Walker.move
#print axioms Walker.light
#print axioms cast_turn
#print axioms realize
#print axioms read_turn
#print axioms actual_square
end
end Serena.Arithmetic
