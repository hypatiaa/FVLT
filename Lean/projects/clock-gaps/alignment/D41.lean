import Init

namespace MicaD41

/-! ### 1. Exact Block-Alignment Split: C_unaligned = F_aligned + C_cross -/

theorem block_alignment_exact_split (C_unal F_al C_cr : Int)
    (h : C_unal = F_al + C_cr) :
    F_al = C_unal - C_cr ∧
    (Int.natAbs F_al : Int) ≤ (Int.natAbs C_unal : Int) + (Int.natAbs C_cr : Int) := by
  omega

/-! ### 2. Mask40.reduction Block-Crossing Bound Strictly Exceeds Y/(G*g) Whenever 2*G*g*t > L -/

theorem mask40_crossing_exceeds_budget (M L G g t : Nat)
    (hL : 0 < L) (hGg : 0 < G * g) (hM : 0 < M)
    (hshift : L < 2 * (G * g) * t) :
    (M * L) / (G * g) < (2 * M + 1) * t := by
  have h1 : M * L < M * (2 * (G * g) * t) := Nat.mul_lt_mul_of_pos_left hshift hM
  have h2 : M * (2 * (G * g) * t) = (G * g) * (2 * M * t) := by grind
  have h3 : M * L < (G * g) * ((2 * M + 1) * t) := by
    have h4 : (G * g) * (2 * M * t) ≤ (G * g) * ((2 * M + 1) * t) :=
      Nat.mul_le_mul_left (G * g) (by grind)
    omega
  exact Nat.div_lt_of_lt_mul h3

/-! ### 3. Diagonal Linear Bound T(j) ≤ j Cannot Reach Exponential Shift Range L = 2^j -/

theorem lt_two_pow : ∀ j : Nat, j < 2 ^ j
  | 0 => by decide
  | j + 1 => by
    have ih := lt_two_pow j
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]; omega
    omega

theorem diagonal_linear_cannot_cover_exponential (T : Nat → Nat)
    (hlin : ∀ j, T j ≤ j) (j : Nat) :
    T j < 2 ^ j :=
  Nat.lt_of_le_of_lt (hlin j) (lt_two_pow j)

/-! ### 4. Negative Shift Determinant Non-Degeneracy for Hughes Theorem 1 -/

theorem negative_shift_det_nonzero (t : Int) (ht : t ≠ 0) :
    (1 : Int) * (-t) - (1 : Int) * 0 ≠ 0 := by
  omega

end MicaD41

#print axioms MicaD41.block_alignment_exact_split
#print axioms MicaD41.mask40_crossing_exceeds_budget
#print axioms MicaD41.diagonal_linear_cannot_cover_exponential
#print axioms MicaD41.negative_shift_det_nonzero
