import Init

namespace MicaMix35

/-! ### 1. Raw Endpoints at g > 1 Are Always Composite (Zero Raw PP and PC) -/

theorem raw_g_gt_1_composite (g a : Nat) (hg : 1 < g) (hdvd : g ∣ a) (hlt : g < a) :
    ∃ d : Nat, d ∣ a ∧ 1 < d ∧ d < a :=
  ⟨g, hdvd, hg, hlt⟩

/-! ### 2. Exact (1, -2, 1) Mean-Field Identity for PP, PC, CC -/

theorem mean_field_1m2p1_identity (P SC : Int) :
    (SC - P) * (SC - P) = P * P + (-(2 * P * SC)) + SC * SC := by
  grind

theorem balanced_forces_pc_neg_cc_pos (P SC : Int) (hP : 0 < P) (hbal : SC = P) :
    -(2 * P * SC) < 0 ∧ 0 < SC * SC ∧ -(2 * P * SC) = -(2 * (P * P)) ∧ SC * SC = P * P := by
  rw [hbal]
  have hsq : 0 < P * P := Int.mul_pos hP hP
  have h2 : 2 * P * P = 2 * (P * P) := by grind
  refine ⟨by omega, hsq, by omega, rfl⟩

/-! ### 3. Sharp Obstruction: PC < 0 and CC > 0 Do Not Force Residual ≤ T -/

theorem pc_neg_cc_pos_insufficient_for_cap (T : Int) (hT : 0 ≤ T) :
    ∃ P SC : Int, 0 < P ∧ -(2 * P * SC) < 0 ∧ 0 < SC * SC ∧ T < (SC - P) * (SC - P) := by
  let SC : Int := T + 2
  refine ⟨1, SC, by omega, ?_, ?_, ?_⟩
  · dsimp [SC]; omega
  · have hpos : 0 < SC := by dsimp [SC]; omega
    exact Int.mul_pos hpos hpos
  · have hdiff : SC - 1 = T + 1 := by dsimp [SC]; omega
    rw [hdiff]
    have hge : T + 1 ≤ (T + 1) * (T + 1) := by
      have hnonneg : 0 ≤ (T + 1) * T := Int.mul_nonneg (by omega) hT
      have hmul : (T + 1) * (T + 1) = (T + 1) * T + (T + 1) := by grind
      omega
    omega

/-! ### 4. Separation of Exact F ≤ 0 from Strict Cap G*g*F > Y -/

theorem exact_F_le_0_implies_not_exc (G g Y F : Int) (hGg : 0 ≤ G * g) (hY : 0 < Y) (hF : F ≤ 0) :
    ¬ (Y < (G * g) * F) := by
  have hle : (G * g) * F ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hGg hF
  omega

end MicaMix35

#print axioms MicaMix35.raw_g_gt_1_composite
#print axioms MicaMix35.mean_field_1m2p1_identity
#print axioms MicaMix35.balanced_forces_pc_neg_cc_pos
#print axioms MicaMix35.pc_neg_cc_pos_insufficient_for_cap
#print axioms MicaMix35.exact_F_le_0_implies_not_exc
