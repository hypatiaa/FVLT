import Momentum
import VernierPhoton
namespace FVLT.Momentum
open FVLT.VernierPhoton

theorem phase_return (bs cs : List Bool) (carrier s : ℝ) :
    sq (run (bs ++ cs) 911) = sq (run bs 911) ↔
    relativePhase (vernierKet carrier 30 1 (s + cs.length)) =
    relativePhase (vernierKet carrier 30 1 s) := by
  rw [window, relativePhase_shift_iff carrier s (by decide : 0 < (30 : ℕ)), mul_one]

theorem phase_step (carrier s : ℝ) :
    relativePhase (vernierKet carrier 30 1 (s + 1)) =
    relativePhase (vernierKet carrier 30 1 s) * beat 30 1 1 := by
  rw [relativePhase_vernierKet, relativePhase_vernierKet]
  unfold beat
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

#print axioms phase_return
#print axioms phase_step
end FVLT.Momentum
