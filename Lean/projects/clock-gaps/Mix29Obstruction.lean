import Init

namespace MicaMix29

/-! ### 1. Exact Diagonal & Nonsquarefree Cancellation Identities -/

theorem nonsqfree_diag_mixed_nonpos (a b : Int) (h : a + b = 0) :
    2 * (a * b) ≤ 0 ∧ a * a + b * b + 2 * (a * b) = 0 := by
  have hb : b = -a := by omega
  subst hb
  have hsq : 0 ≤ a * a := by
    by_cases ha : 0 ≤ a
    · exact Int.mul_nonneg ha ha
    · have hna : 0 ≤ -a := by omega
      have h1 : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
      rw [← h1]
      exact Int.mul_nonneg hna hna
  constructor
  · have hneg : a * (-a) = -(a * a) := Int.mul_neg a a
    omega
  · have h1 : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    have h2 : a * (-a) = -(a * a) := Int.mul_neg a a
    omega

theorem pair_fourway_identity (a1 a2 c1 c2 : Int) :
    (a1 + a2) * (c1 + c2) = a1 * c1 + a2 * c2 + a1 * c2 + a2 * c1 := by
  simp [Int.add_mul, Int.mul_add]
  omega

theorem nonsqfree_pair_fourway_vanishes (a1 a2 c1 c2 : Int)
    (h : a1 + a2 = 0 ∨ c1 + c2 = 0) :
    a1 * c1 + a2 * c2 + a1 * c2 + a2 * c1 = 0 := by
  rw [← pair_fourway_identity]
  rcases h with ha | hc
  · rw [ha, Int.zero_mul]
  · rw [hc, Int.mul_zero]

/-! ### 2. Level 1 Obstruction: Negative Block Mixed Term Cannot Force Any Upper Bound -/

theorem level1_neg_block_mixed_no_force (S : Int) (hS : 0 ≤ S) (B : Int) :
    ∃ sI sII : Int, sI + sII = S ∧ 2 * (sI * sII) < B := by
  let h : Int := if B ≤ 0 then 1 - B else 1
  have hh : 1 ≤ h := by
    dsimp [h]
    split <;> omega
  have hB : -2 * h < B := by
    dsimp [h]
    split <;> omega
  refine ⟨S + h, -h, by omega, ?_⟩
  have h1 : (S + h) * (-h) = -(S * h) - (h * h) := by
    rw [Int.add_mul, Int.mul_neg, Int.mul_neg]
    omega
  have hSh : 0 ≤ S * h := Int.mul_nonneg hS (by omega)
  have hhh : h ≤ h * h := by
    have hge : 0 ≤ h * (h - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at hge
    omega
  omega

/-! ### 3. Level 2 Obstruction: Negative Per-(g,t) Mixed Term Cannot Force F(g,t) ≤ T -/

theorem level2_neg_gt_mixed_no_force (T : Int) (hT : 0 ≤ T) :
    ∃ F11 F22 F12 F21 : Int,
      F12 + F21 < 0 ∧ F11 + F22 + F12 + F21 > T := by
  refine ⟨T + 2, 0, -1, 0, by omega, by omega⟩

theorem asymmetric_orientations_exist :
    ∃ a1 a2 c1 c2 : Int, a1 * c2 ≠ a2 * c1 := by
  refine ⟨1, 0, 0, 1, by decide⟩

end MicaMix29

#print axioms MicaMix29.nonsqfree_diag_mixed_nonpos
#print axioms MicaMix29.pair_fourway_identity
#print axioms MicaMix29.nonsqfree_pair_fourway_vanishes
#print axioms MicaMix29.level1_neg_block_mixed_no_force
#print axioms MicaMix29.level2_neg_gt_mixed_no_force
#print axioms MicaMix29.asymmetric_orientations_exist
