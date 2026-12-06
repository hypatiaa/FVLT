import IntervalUnionRecurrence
import IntervalUnionRunning

namespace FVLT.IntervalUnion

open IntervalUnionRunning (leftMax leftHas hasFlag twoModeCandidates)

/-- The compatible prefix followed by the left endpoint's contribution. -/
def opening (d : Input) (required : Bool) (i : ℕ) : Score :=
  solve d (d.past i) required + (d.left i : Score)

theorem solve_required_le_unrestricted (d : Input) (n : ℕ) :
    solve d n true ≤ solve d n false := by
  apply (solve_le_iff d n true _).2
  intro u legal _
  exact every_legal_score_le d n false u legal (by simp [meets])

/-- The unrestricted recurrence uses one running maximum for all starts. -/
theorem solve_succ_unrestricted (d : Input) (j : ℕ) :
    solve d (j + 1) false =
      max (solve d j false)
        (leftMax (opening d false) (d.first j) j + (d.right j : Score)) := by
  rw [solve_succ_eq, ← IntervalUnionRunning.unrestrictedCandidates_factor]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  simp [opening, Input.weight, WithBot.coe_add, add_assoc]

/-- The marked recurrence uses two running maxima, according to whether the
strip is hit in the earlier prefix or in the component ending at `j`. -/
theorem solve_succ_withStrip (d : Input) (j : ℕ) :
    solve d (j + 1) true =
      max (solve d j true)
        (max (leftMax (opening d true) (d.first j) j)
          (leftHas d.strip (opening d false) (d.first j) j) + (d.right j : Score)) := by
  classical
  rw [solve_succ_eq, ← IntervalUnionRunning.twoModeCandidates_factor, twoModeCandidates]
  congr 1
  apply Finset.sup_congr rfl
  intro i _
  have hit : d.touches i j = true ↔ hasFlag d.strip i j := d.touches_eq_true i j
  by_cases flag : hasFlag d.strip i j
  · have le : opening d true i ≤ opening d false i :=
      add_le_add_left (solve_required_le_unrestricted d (d.past i)) _
    simp only [flag, ↓reduceIte]
    rw [max_eq_right le]
    simp [hit.mpr flag, opening, Input.weight, WithBot.coe_add, add_assoc]
  · have noHit : d.touches i j = false := by
      cases ht : d.touches i j
      · rfl
      · exact (flag (hit.mp ht)).elim
    simp [flag, noHit, opening, Input.weight, WithBot.coe_add, add_assoc]

#print axioms solve_required_le_unrestricted
#print axioms solve_succ_unrestricted
#print axioms solve_succ_withStrip

end FVLT.IntervalUnion
