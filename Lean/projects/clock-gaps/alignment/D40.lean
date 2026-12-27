import Init

namespace MicaD40

/-! ### 1. Exact Identity Connecting D = CC - PP, F = PP + PC + CC, and A = PC + 2*PP -/

theorem D_eq_F_minus_A (PP PC CC : Int) :
    CC - PP = (PP + PC + CC) - (PC + 2 * PP) := by
  omega

/-! ### 2. Per-Gap Bounds on |A| and |D| Force |F| ≤ B on Every Gap -/

theorem D_and_A_imply_F_cap (A D BA BD B : Int)
    (hA : (Int.natAbs A : Int) ≤ BA) (hD : (Int.natAbs D : Int) ≤ BD) (hsum : BA + BD ≤ B) :
    (Int.natAbs (A + D) : Int) ≤ B := by
  omega

/-! ### 3. Positive Composite Control Breaks Any Cap on D = CC - PP -/

theorem comp_pos_D_breaks_cap (P B : Int) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    ∃ C : Int, P < C ∧ B < C * C - P * P := by
  refine ⟨P + B + 1, by omega, ?_⟩
  have h1 : (P + B + 1) * (P + B + 1) - P * P = (B + 1) * (2 * P + B + 1) := by grind
  have h2 : 0 ≤ (B + 1) * (2 * P + B) := Int.mul_nonneg (by omega) (by omega)
  have h3 : (B + 1) * (2 * P + B + 1) = (B + 1) * (2 * P + B) + (B + 1) := by grind
  omega

/-! ### 4. Logarithmic Rate vs Fixed-Power Cap: If (log Y)^3 < G^2 Then Y/(log Y)^(3/2) > Y/G -/

/-- Exact squared-integer form: if G > 0, Llog > 0, Y > 0, and Llog^3 < G^2,
    then (Y / G)^2 * Llog^3 < Y^2 (i.e. Y / Llog^(3/2) > Y / G). -/
theorem log_rate_exceeds_power_cap (Y G Llog : Nat)
    (hY : 0 < Y) (hGap : Llog ^ 3 < G ^ 2) :
    Y ^ 2 * Llog ^ 3 < Y ^ 2 * G ^ 2 := by
  have hY2 : 0 < Y ^ 2 := Nat.pow_pos hY
  exact Nat.mul_lt_mul_of_pos_left hGap hY2

end MicaD40

#print axioms MicaD40.D_eq_F_minus_A
#print axioms MicaD40.D_and_A_imply_F_cap
#print axioms MicaD40.comp_pos_D_breaks_cap
#print axioms MicaD40.log_rate_exceeds_power_cap
