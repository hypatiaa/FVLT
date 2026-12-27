import Init

namespace MicaA39

/-! ### 1. Two-Direction Triangle Bound: |A_+ + A_-| ≤ |A_+| + |A_-| ≤ N_+ + N_- -/

theorem two_direction_triangle_bound (Ap Am Np Nm : Int)
    (hp : (Int.natAbs Ap : Int) ≤ Np) (hm : (Int.natAbs Am : Int) ≤ Nm) :
    (Int.natAbs (Ap + Am) : Int) ≤ (Int.natAbs Ap : Int) + (Int.natAbs Am : Int) ∧
    (Int.natAbs (Ap + Am) : Int) ≤ Np + Nm := by
  omega

/-! ### 2. Same-Sign Directions Have Zero Between-Direction Cancellation -/

theorem same_sign_no_between_cancellation (Ap Am : Int)
    (h : (0 ≤ Ap ∧ 0 ≤ Am) ∨ (Ap ≤ 0 ∧ Am ≤ 0)) :
    Int.natAbs (Ap + Am) = Int.natAbs Ap + Int.natAbs Am := by
  omega

/-! ### 3. comp_pos Saturates Both Directions (Logarithmic Barrier Obstruction) -/

theorem comp_pos_saturates_direction_bound (PP Np Nm : Int) :
    (PP - (Np - PP)) + (PP - (Nm - PP)) = 4 * PP - (Np + Nm) := by
  omega

/-! ### 4. Boundary Shifts Pass Without Sign Cancellation When N_+ + N_- ≤ B -/

theorem boundary_unsigned_beats_budget (Ap Am Np Nm B : Int)
    (hp : (Int.natAbs Ap : Int) ≤ Np) (hm : (Int.natAbs Am : Int) ≤ Nm)
    (hB : Np + Nm ≤ B) :
    (Int.natAbs (Ap + Am) : Int) ≤ B := by
  omega

end MicaA39

#print axioms MicaA39.two_direction_triangle_bound
#print axioms MicaA39.same_sign_no_between_cancellation
#print axioms MicaA39.comp_pos_saturates_direction_bound
#print axioms MicaA39.boundary_unsigned_beats_budget
