import Init

namespace Clipping

def pp (x : Int) : Int := max 0 x
def A (L R Q : Int) : Int := 2 * L^2 + 2 * R^2 - Q
def B (L R Q : Int) : Int := (L + R)^2 - Q
def D (L R : Int) : Int := (L - R)^2
def P (L R Q : Int) : Int := pp (A L R Q)
def T (L R Q : Int) : Int := pp (B L R Q)

theorem sq_eq (n : Int) : n^2 = n * n := by
  simp [Int.pow_succ]

theorem A_eq_B_add_D (L R Q : Int) : A L R Q = B L R Q + D L R := by
  unfold A B D
  simp [sq_eq, Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.two_mul]
  omega

theorem D_nonneg (L R : Int) : 0 ≤ D L R := by
  exact Int.sq_nonneg (L - R)

theorem pp_nonneg (x : Int) : 0 ≤ pp x := by
  exact Int.le_max_left 0 x

theorem pp_add_min (x d : Int) (hd : 0 ≤ d) :
    pp (x + d) = pp x + min (pp (x + d)) d := by
  by_cases hx : 0 ≤ x
  · have hxd : 0 ≤ x + d := by omega
    simp only [pp, Int.max_eq_right hx, Int.max_eq_right hxd]
    rw [Int.min_eq_right (by omega : d ≤ x + d)]
  · have hx0 : x ≤ 0 := by omega
    by_cases hxd : 0 ≤ x + d
    · simp only [pp, Int.max_eq_left hx0, Int.max_eq_right hxd]
      rw [Int.min_eq_left (by omega : x + d ≤ d)]
      omega
    · have hxd0 : x + d ≤ 0 := by omega
      simp only [pp, Int.max_eq_left hx0, Int.max_eq_left hxd0]
      rw [Int.min_eq_left hd]
      omega

theorem pp_eq_max_sub (x d : Int) (hd : 0 ≤ d) :
    pp x = max 0 (pp (x + d) - d) := by
  by_cases hx : 0 ≤ x
  · have hxd : 0 ≤ x + d := by omega
    have hsub : x + d - d = x := by omega
    simp only [pp, Int.max_eq_right hx, Int.max_eq_right hxd, hsub]
  · have hx0 : x ≤ 0 := by omega
    by_cases hxd : 0 ≤ x + d
    · have hxd0 : x + d - d ≤ 0 := by omega
      simp only [pp, Int.max_eq_left hx0, Int.max_eq_right hxd,
        Int.max_eq_left hxd0]
    · have hxd0 : x + d ≤ 0 := by omega
      have hsub : 0 - d ≤ 0 := by omega
      simp only [pp, Int.max_eq_left hx0, Int.max_eq_left hxd0,
        Int.max_eq_left hsub]

theorem pp_sub_pp_neg (x d : Int) (hd : 0 ≤ d) :
    pp (x + d) - pp x = d - min d (pp (-x)) := by
  by_cases hx : 0 ≤ x
  · have hxd : 0 ≤ x + d := by omega
    have hnx : -x ≤ 0 := by omega
    simp only [pp, Int.max_eq_right hxd, Int.max_eq_right hx,
      Int.max_eq_left hnx, Int.min_eq_right hd]
    omega
  · have hx0 : x ≤ 0 := by omega
    have hnx : 0 ≤ -x := by omega
    simp only [pp, Int.max_eq_left hx0, Int.max_eq_right hnx]
    by_cases hxd : 0 ≤ x + d
    · have hle : -x ≤ d := by omega
      simp only [Int.max_eq_right hxd, Int.min_eq_right hle]
      omega
    · have hxd0 : x + d ≤ 0 := by omega
      have hle : d ≤ -x := by omega
      simp only [Int.max_eq_left hxd0, Int.min_eq_left hle]
      omega

theorem clipping_identity (L R Q : Int) :
    P L R Q = T L R Q + min (P L R Q) (D L R) := by
  unfold P T
  rw [A_eq_B_add_D L R Q]
  exact pp_add_min (B L R Q) (D L R) (D_nonneg L R)

theorem clipping_loss (L R Q : Int) :
    P L R Q - T L R Q = min (P L R Q) (D L R) := by
  have h := clipping_identity L R Q
  omega

theorem clipping_gap_negative_part (L R Q : Int) :
    P L R Q - T L R Q = D L R - min (D L R) (pp (-B L R Q)) := by
  unfold P T
  rw [A_eq_B_add_D L R Q]
  exact pp_sub_pp_neg (B L R Q) (D L R) (D_nonneg L R)

theorem T_eq_max_P_sub_D (L R Q : Int) :
    T L R Q = max 0 (P L R Q - D L R) := by
  unfold P T
  rw [A_eq_B_add_D L R Q]
  exact pp_eq_max_sub (B L R Q) (D L R) (D_nonneg L R)

theorem T_le_P (L R Q : Int) : T L R Q ≤ P L R Q := by
  have h := clipping_identity L R Q
  have hp : 0 ≤ P L R Q := pp_nonneg (A L R Q)
  have hd : 0 ≤ D L R := D_nonneg L R
  have hm : 0 ≤ min (P L R Q) (D L R) := Int.le_min.mpr ⟨hp, hd⟩
  omega

theorem P_le_T_add_D (L R Q : Int) : P L R Q ≤ T L R Q + D L R := by
  have h := clipping_identity L R Q
  have hm : min (P L R Q) (D L R) ≤ D L R := Int.min_le_right _ _
  omega

theorem clipping_bounds (L R Q : Int) :
    T L R Q ≤ P L R Q ∧ P L R Q ≤ T L R Q + D L R :=
  ⟨T_le_P L R Q, P_le_T_add_D L R Q⟩

end Clipping

#print axioms Clipping.sq_eq
#print axioms Clipping.A_eq_B_add_D
#print axioms Clipping.D_nonneg
#print axioms Clipping.pp_nonneg
#print axioms Clipping.pp_add_min
#print axioms Clipping.pp_eq_max_sub
#print axioms Clipping.pp_sub_pp_neg
#print axioms Clipping.clipping_identity
#print axioms Clipping.clipping_loss
#print axioms Clipping.clipping_gap_negative_part
#print axioms Clipping.T_eq_max_P_sub_D
#print axioms Clipping.T_le_P
#print axioms Clipping.P_le_T_add_D
#print axioms Clipping.clipping_bounds
