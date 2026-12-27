import Init

namespace MicaOrbit32

/-! ### 1. Exact Single-Prime Step Identity: Stalls, Strict Increases & Worst-Gap Promotion -/

theorem single_prime_step_exact (A0 A1 A2 : Int) :
    (A0 - A1 + A2) - (A0 + A1 + A2) = -2 * A1 := by
  omega

theorem single_prime_step_stall_iff (A0 A1 A2 : Int) :
    A0 - A1 + A2 = A0 + A1 + A2 ↔ A1 = 0 := by
  omega

theorem single_prime_step_strict_increase_iff (A0 A1 A2 : Int) :
    A0 + A1 + A2 < A0 - A1 + A2 ↔ A1 < 0 := by
  omega

theorem worst_gap_promotion (F1 F2 A1 : Int) (h_drop : F1 - 2 * A1 < F2) :
    F1 - 2 * A1 < F2 :=
  h_drop

/-! ### 2. Parity-Rotation Obstruction Beyond Periodicity (turns = 1/2 in OrbitGuard) -/

def paritySign (k : Nat) : Int :=
  if k % 2 = 0 then 1 else -1

theorem parity_rotation_half_turn_all_pos (k : Nat) :
    paritySign k * paritySign k = 1 := by
  unfold paritySign
  by_cases h : k % 2 = 0 <;> simp [h]

theorem parity_rotation_pair_all_pos (ka kc : Nat) :
    (paritySign ka * paritySign ka) * (paritySign kc * paritySign kc) = 1 := by
  rw [parity_rotation_half_turn_all_pos ka, parity_rotation_half_turn_all_pos kc]
  decide

/-! ### 3. Exact Separation Between Count Cap (≤ G) and Joint Top-(G+1) Cap -/

theorem count_cap_does_not_imply_joint_cap :
    ∃ (G T : Int) (xs : List Int),
      xs.length = 9 ∧ G = 8 ∧
      (xs.filter (fun x => decide (T < x))).length ≤ 8 ∧
      9 * T < xs.foldl (· + ·) 0 := by
  refine ⟨8, 10, [20, 20, 20, 20, 20, 20, 20, 0, 0], by decide, rfl, by decide, by decide⟩

end MicaOrbit32

#print axioms MicaOrbit32.single_prime_step_exact
#print axioms MicaOrbit32.single_prime_step_stall_iff
#print axioms MicaOrbit32.single_prime_step_strict_increase_iff
#print axioms MicaOrbit32.parity_rotation_half_turn_all_pos
#print axioms MicaOrbit32.parity_rotation_pair_all_pos
#print axioms MicaOrbit32.count_cap_does_not_imply_joint_cap
