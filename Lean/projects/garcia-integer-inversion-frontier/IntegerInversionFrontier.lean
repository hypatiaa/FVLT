import GarciaBalance

/-! Finite signed Möbius cells for the García denominator band. The divisor
convolution cancels the full-window columns at every product index above one. -/

namespace AtlasPairs.InversionFrontier

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

/-- The exact band after dividing both integer denominators by a product index. -/
def invertedWindow (N k U : ℕ) : Finset ℕ :=
  (Icc 1 (N / k)).filter fun q =>
    N < 2 * k * q ∧ q.Coprime (6 * k) ∧ q ≤ U

def invertedSum (N k U : ℕ) : ℝ :=
  ∑ q ∈ invertedWindow N k U, (μ q : ℝ)

/-- The written Möbius-inversion layer's summand at common divisor `d` and
inversion divisor `ell`. -/
def cell (N Y d ell : ℕ) : ℝ :=
  (μ ell : ℝ) *
    (invertedSum N (d * ell) (N / (d * ell)) ^ 2 -
      invertedSum N (d * ell) (Y / ell) ^ 2)

theorem invertedSum_one (N : ℕ) : invertedSum N 1 N = bandSum N := by
  unfold invertedSum bandSum
  congr 1
  ext q
  simp only [invertedWindow, denominatorBand, mem_filter, mem_Icc,
    Nat.div_one, mul_one]
  omega

/-- In the first factorization column the square survives unchanged. -/
theorem leading_cell (N Y : ℕ) (hY : 2 * Y ≤ N) :
    cell N Y 1 1 = bandSum N ^ 2 := by
  have hempty : invertedWindow N 1 Y = ∅ := by
    ext q
    constructor
    · intro hq
      exfalso
      simp only [invertedWindow, mem_filter, mul_one] at hq
      omega
    · simp
  simp [cell, invertedSum_one, show invertedSum N 1 Y = 0 by simp [invertedSum, hempty]]

/-- Every truncated cell vanishes when its common divisor is below the
cutoff. No size estimate for a Möbius prefix is used. -/
theorem truncated_sum_eq_zero (N Y d ell : ℕ) (hY : 2 * d * Y ≤ N) :
    invertedSum N (d * ell) (Y / ell) = 0 := by
  have hempty : invertedWindow N (d * ell) (Y / ell) = ∅ := by
    ext q
    constructor
    · intro hq
      exfalso
      simp only [invertedWindow, mem_filter] at hq
      obtain ⟨_, hlarge, _, hsmall⟩ := hq
      have hmul : ell * q ≤ Y := by
        calc
          ell * q ≤ ell * (Y / ell) := Nat.mul_le_mul_left ell hsmall
          _ ≤ Y := by simpa only [mul_comm] using Nat.div_mul_le_self Y ell
      have hupper : 2 * (d * ell) * q ≤ N := by
        calc
          2 * (d * ell) * q = (2 * d) * (ell * q) := by ac_rfl
          _ ≤ 2 * d * Y := Nat.mul_le_mul_left _ hmul
          _ ≤ N := hY
      exact (not_lt_of_ge hupper) hlarge
    · simp
  simp [invertedSum, hempty]

private theorem cube_root_window (N : ℕ) (hN : 2 ≤ N) :
    2 * Nat.nthRoot 3 N ≤ N := by
  let y := Nat.nthRoot 3 N
  have hc : y ^ 3 ≤ N := Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide))
  change 2 * y ≤ N
  by_cases hy : y ≤ 1
  · omega
  · have hp : 2 ≤ y * y :=
      by nlinarith [Nat.mul_le_mul (by omega : 2 ≤ y) (by omega : 2 ≤ y)]
    calc
      2 * y ≤ (y * y) * y := Nat.mul_le_mul_right _ hp
      _ = y ^ 3 := by ring
      _ ≤ N := hc

theorem cube_root_leading_cell (N : ℕ) (hN : 2 ≤ N) :
    cell N (Nat.nthRoot 3 N) 1 1 = bandSum N ^ 2 :=
  leading_cell N _ (cube_root_window N hN)

private theorem sum_moebius_divisors (k : ℕ) :
    (∑ ell ∈ k.divisors, (μ ell : ℝ)) = if k = 1 then 1 else 0 := by
  have idn := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  change (μ * ζ : ArithmeticFunction ℤ) k = _ at idn
  rw [coe_mul_zeta_apply, one_apply] at idn
  split_ifs with hk
  · simp [hk]
  · exact_mod_cast (by simpa [hk] using idn : (∑ ell ∈ k.divisors, μ ell) = (0 : ℤ))

/-- The coefficient obtained by substituting the integer scalar forward sum
into its inverse and grouping by the product of the two divisor indices. -/
theorem scalar_inverse_coefficient (k : ℕ) :
    (∑ ell ∈ k.divisors, (μ ell : ℝ) / k) = if k = 1 then 1 else 0 := by
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_moebius_divisors]
  split_ifs with hk
  · subst k
    norm_num
  · simp

/-- For squarefree, coprime-to-six product `k`, all factorizations are
admissible. This theorem evaluates their full-window sum, before the
truncated terms are subtracted. -/
theorem full_column (N k : ℕ) :
    (∑ ell ∈ k.divisors, (μ ell : ℝ) * invertedSum N k (N / k) ^ 2) =
      if k = 1 then bandSum N ^ 2 else 0 := by
  rw [← sum_mul, sum_moebius_divisors]
  split_ifs with hk
  · subst k
    simp [invertedSum_one]
  · simp

/-- After grouping admissible full-window cells by their product, the entire
sum is the singleton square. -/
theorem full_columns_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ (Icc 1 N).filter (fun k => k.Coprime 6 ∧ Squarefree k),
      ∑ ell ∈ k.divisors, (μ ell : ℝ) * invertedSum N k (N / k) ^ 2) =
        bandSum N ^ 2 := by
  simp_rw [full_column]
  simp [sum_ite_eq', hN]

/-- Bounding absolute cells separately requires bounding the band square
itself, even if the target only needs an upper bound for the signed sum. -/
theorem band_square_le_cell_triangle (N : ℕ) (hN : 2 ≤ N)
    (cells : Finset (ℕ × ℕ)) (hone : (1, 1) ∈ cells) :
    bandSum N ^ 2 ≤
      ∑ z ∈ cells, |cell N (Nat.nthRoot 3 N) z.1 z.2| := by
  have h :=
    single_le_sum (f := fun z : ℕ × ℕ => |cell N (Nat.nthRoot 3 N) z.1 z.2|)
      (fun z _ => abs_nonneg (cell N (Nat.nthRoot 3 N) z.1 z.2)) hone
  simpa [cube_root_leading_cell N hN, abs_of_nonneg (sq_nonneg (bandSum N))] using h

/-- One-sided converse using the same signed high-pair residual as the atlas. -/
theorem band_square_le_residual_add_low_error (N Y : ℕ) :
    bandSum N ^ 2 ≤
      ((∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y) + N +
        |(∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y| := by
  have split := cube_root_balance_identity N Y
  have hdiag := (bandDiagonal_bounds N).2
  have hlow := le_abs_self
    ((∑ z ∈ actualPairs N Y, pairWeight z) - (N : ℝ) * pairCoefficient Y)
  linarith only [split, hdiag, hlow]

/-- The cube-root low-pair count and nonnegativity of the surviving square
already control the negative side of the signed residual. -/
theorem cube_root_residual_lower_bound {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      let Y := Nat.nthRoot 3 N;
      -C * (N : ℝ) ^ (1 + e) ≤
        (∑ z ∈ highPairs N Y, pairWeight z) + (N : ℝ) * pairCoefficient Y := by
  obtain ⟨A, hA, herr⟩ := actual_cube_root_error he
  refine ⟨A + 1, by positivity, ?_⟩
  intro N hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlinear : (N : ℝ) ≤ (N : ℝ) ^ (1 + e) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hNreal
      (show (1 : ℝ) ≤ 1 + e by linarith)
  have hE : |(∑ z ∈ actualPairs N (Nat.nthRoot 3 N), pairWeight z) -
      (N : ℝ) * pairCoefficient (Nat.nthRoot 3 N)| ≤ A * (N : ℝ) ^ (1 + e) :=
    herr N hN
  linarith only [band_square_le_residual_add_low_error N (Nat.nthRoot 3 N),
    hE, hlinear, sq_nonneg (bandSum N)]

#print axioms cube_root_leading_cell
#print axioms truncated_sum_eq_zero
#print axioms scalar_inverse_coefficient
#print axioms full_column
#print axioms full_columns_sum
#print axioms band_square_le_cell_triangle
#print axioms band_square_le_residual_add_low_error
#print axioms cube_root_residual_lower_bound

end

end AtlasPairs.InversionFrontier
