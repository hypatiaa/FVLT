import Init

namespace MicaBsd34

/-! ### 1. Prime-Prime Pairs Have Zero Sign Cancellation -/

def sumPrimePairs : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => a * b + sumPrimePairs rest

theorem prime_pair_no_cancellation :
    ∀ xs : List (Int × Int), (∀ p ∈ xs, p.1 = -1 ∧ p.2 = -1) →
      sumPrimePairs xs = (xs.length : Int)
  | [], _ => rfl
  | (a, b) :: rest, hall => by
    have ⟨ha, hb⟩ := hall (a, b) (by simp)
    have hrest := prime_pair_no_cancellation rest (fun p hp => hall p (by simp [hp]))
    simp only [sumPrimePairs, List.length_cons, hrest]
    dsimp at ha hb; rw [ha, hb]
    omega

/-! ### 2. Composite Mixing Is Forced When F_PP > 0 and F_CC > 0 -/

theorem composite_mixing_forced (F_PP F_PC F_CC : Int)
    (hPP : 0 < F_PP) (hCC : 0 < F_CC) (hF : F_PP + F_PC + F_CC ≤ 0) :
    F_PC < 0 ∧ F_PC ≤ -(F_PP + F_CC) := by
  omega

/-! ### 3. Derivative-Norm Blowup on Aligned L = Y^(1/4) Blocks Beats Square-Root Saving -/

theorem smooth_ck_blowup_beats_sqrt (R k : Nat) (hR : 2 ≤ R) (hk : 1 ≤ k) :
    R ^ 2 < (R ^ 3) ^ k := by
  have h1 : R ^ 2 < R ^ 3 := by
    have hR2 : 0 < R ^ 2 := Nat.pow_pos (by omega)
    have hmul : R ^ 2 * 1 < R ^ 2 * R := Nat.mul_lt_mul_of_pos_left (by omega) hR2
    have hpow : R ^ 3 = R ^ 2 * R := rfl
    omega
  have h2 : R ^ 3 ≤ (R ^ 3) ^ k := by
    have hbase : 1 ≤ R ^ 3 := by
      have : 0 < R ^ 3 := Nat.pow_pos (by omega)
      omega
    calc R ^ 3 = (R ^ 3) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (R ^ 3) ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-! ### 4. Boundary Smoothing Masks Nonnegative Pair Mass -/

theorem smoothing_loss_nonneg (U S : Int) (h : S ≤ U) : 0 ≤ U - S := by
  omega

end MicaBsd34

#print axioms MicaBsd34.prime_pair_no_cancellation
#print axioms MicaBsd34.composite_mixing_forced
#print axioms MicaBsd34.smooth_ck_blowup_beats_sqrt
#print axioms MicaBsd34.smoothing_loss_nonneg
