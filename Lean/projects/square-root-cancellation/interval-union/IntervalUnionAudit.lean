import IntervalUnionRecurrence

namespace FVLT.IntervalUnion

/-- Two separated two-position blocks. The first has three neighbors and
contains the only strip position. The second has no neighbors. -/
def twoBlockFixture : Input :=
  ofCounts
    (fun i => if 2 ≤ i then 2 else 0)
    (fun j => if 2 ≤ j then 2 else 0)
    (fun i => if 2 ≤ i then 3 else 0)
    (fun _ => 3)
    (fun i => decide (i = 0))
    (by intro i; split <;> omega)

#eval decide (solve twoBlockFixture 4 false = ((2 : ℤ) : Score))
#eval decide (solve twoBlockFixture 4 true = ((1 : ℤ) : Score))

theorem fixture_empty_strip_impossible : solve twoBlockFixture 0 true = ⊥ := by
  rw [solve]
  rfl

#print axioms Input.touches_eq_true
#print axioms ofCounts_weight
#print axioms solve_le_iff
#print axioms every_legal_score_le
#print axioms solve_attains
#print axioms solve_succ_eq
#print axioms fixture_empty_strip_impossible

end FVLT.IntervalUnion
