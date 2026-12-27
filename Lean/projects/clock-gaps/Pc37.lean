import Init

namespace MicaPc37

/-! ### 1. Exact Disjoint Partition: Total Failures = Unrepaid (H > B) + New (PC > 0) Failures -/

def countFail (B : Int) : List (Int × Int) → Nat
  | [] => 0
  | (H, PC) :: xs => (if H + PC > B then 1 else 0) + countFail B xs

def countUnrepaidH (B : Int) : List (Int × Int) → Nat
  | [] => 0
  | (H, PC) :: xs => (if H > B ∧ H + PC > B then 1 else 0) + countUnrepaidH B xs

def countNewPCPos (B : Int) : List (Int × Int) → Nat
  | [] => 0
  | (H, PC) :: xs => (if H ≤ B ∧ PC > 0 ∧ H + PC > B then 1 else 0) + countNewPCPos B xs

theorem failure_partition_exact (B : Int) :
    ∀ xs : List (Int × Int), countFail B xs = countUnrepaidH B xs + countNewPCPos B xs
  | [] => rfl
  | (H, PC) :: xs => by
    have ih := failure_partition_exact B xs
    simp only [countFail, countUnrepaidH, countNewPCPos, ih]
    split <;> split <;> split <;> omega

/-! ### 2. Prime-Sign Flip Leaves H = PP + CC Identical While Flipping PC Sign -/

theorem prime_flip_invariance_of_H (P SC : Int) :
    ((-P) * (-P) + SC * SC = P * P + SC * SC) ∧
    (2 * (-P) * SC = -(2 * P * SC)) := by
  constructor <;> grind

/-! ### 3. comp_pos Obstruction: PC < 0 Everywhere Yet H > B Remains Unrepaid -/

theorem comp_pos_unrepaid_despite_pc_neg (B : Int) (hB : 0 ≤ B) :
    ∃ P C : Int, 0 < P ∧ P < C ∧ -(2 * P * C) < 0 ∧
      B < P * P + C * C ∧ B < (P * P + C * C) + (-(2 * P * C)) := by
  refine ⟨1, B + 2, by omega, by omega, by omega, ?_, ?_⟩
  · have h1 : 0 ≤ (B + 2) * (B + 1) := Int.mul_nonneg (by omega) (by omega)
    have h2 : (B + 2) * (B + 2) = (B + 2) * (B + 1) + (B + 2) := by grind
    omega
  · have hF : (1 * 1 + (B + 2) * (B + 2)) + -(2 * 1 * (B + 2)) = (B + 1) * (B + 1) := by grind
    have h1 : 0 ≤ (B + 1) * B := Int.mul_nonneg (by omega) hB
    have h2 : (B + 1) * (B + 1) = (B + 1) * B + (B + 1) := by grind
    omega

/-! ### 4. Logical Equivalence of Same-Gap Offset + No New PC>0 Failures with F ≤ B -/

theorem same_gap_offset_equiv_F_cap (H PC B : Int) :
    H + PC ≤ B ↔ (H > B → -PC ≥ H - B) ∧ (H ≤ B → PC ≤ B - H) := by
  omega

end MicaPc37

#print axioms MicaPc37.failure_partition_exact
#print axioms MicaPc37.prime_flip_invariance_of_H
#print axioms MicaPc37.comp_pos_unrepaid_despite_pc_neg
#print axioms MicaPc37.same_gap_offset_equiv_F_cap
