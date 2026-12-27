import Init

namespace MicaD43

/-! ### 1. Exact Markov Bridge: sum F(t)^2 ≤ G * B^2 → #{t : F(t) > B} ≤ G -/

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def countExc (B : Int) : List Int → Nat
  | [] => 0
  | x :: xs => (if x > B then 1 else 0) + countExc B xs

theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hna : 0 ≤ -a := by omega
    have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hna hna

theorem markov_sum_bound (B : Int) (hB : 0 ≤ B) :
    ∀ xs : List Int, (countExc B xs : Int) * (B * B) ≤ sumSq xs
  | [] => by simp [countExc, sumSq]
  | x :: xs => by
    have ih := markov_sum_bound B hB xs
    simp only [countExc, sumSq]
    split
    · rename_i hgt
      have hsq : B * B ≤ x * x := by
        have h1 : B * B ≤ B * x := Int.mul_le_mul_of_nonneg_left (by omega) hB
        have h2 : B * x ≤ x * x := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hcast : ((1 + countExc B xs : Nat) : Int) * (B * B) =
          B * B + (countExc B xs : Int) * (B * B) := by
        have : ((1 + countExc B xs : Nat) : Int) = 1 + (countExc B xs : Int) := by omega
        rw [this]; grind
      omega
    · have hsqx : 0 ≤ x * x := sq_nonneg x
      have hcast : ((0 + countExc B xs : Nat) : Int) = (countExc B xs : Int) := by omega
      rw [hcast]
      omega

theorem markov_exception_cap (B : Int) (G : Nat) (xs : List Int)
    (hB : 0 < B) (hE2 : sumSq xs ≤ (G : Int) * (B * B)) :
    countExc B xs ≤ G := by
  have hM := markov_sum_bound B (by omega) xs
  have hBB : 0 < B * B := Int.mul_pos hB hB
  have hle : (countExc B xs : Int) * (B * B) ≤ (G : Int) * (B * B) := by omega
  by_cases h : countExc B xs ≤ G
  · exact h
  · exfalso
    have hgt : (G : Int) < (countExc B xs : Int) := by omega
    have hmul : (G : Int) * (B * B) < (countExc B xs : Int) * (B * B) :=
      Int.mul_lt_mul_of_pos_right hgt hBB
    omega

/-! ### 2. Same-Residue V(r)^2 Is Strictly Only Part of F^2 (Both Signs of Cross-Residue) -/

theorem same_residue_part_of_F_sq :
    ((1 + 1 : Int) * (1 + 1) > 1 * 1 + 1 * 1) ∧
    ((1 + (-1) : Int) * (1 + (-1)) < 1 * 1 + (-1) * (-1)) := by
  decide

/-! ### 3. Exact 2-Adic Harmonic Interference Identity -/

theorem harmonic_interference_identity (F0 Fh : Int) :
    (F0 + Fh) * (F0 + Fh) = F0 * F0 + Fh * Fh + 2 * F0 * Fh := by
  grind

end MicaD43

#print axioms MicaD43.markov_sum_bound
#print axioms MicaD43.markov_exception_cap
#print axioms MicaD43.same_residue_part_of_F_sq
#print axioms MicaD43.harmonic_interference_identity
