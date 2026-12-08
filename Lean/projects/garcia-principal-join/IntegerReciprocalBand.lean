import Mathlib

/-! Exact reindexing between the reciprocal and integer-radius registers.
The coefficient sum uses the recovered positive denominator as its integer address. -/

namespace FVLT.IntegerReciprocalBand

open scoped ArithmeticFunction.Moebius

def reciprocalAddress : ℕ ↪ ℚ where
  toFun n := (n : ℚ)⁻¹
  inj' := by
    intro m n h
    have h' := congrArg (fun x : ℚ => x⁻¹) h
    change ((m : ℚ)⁻¹)⁻¹ = ((n : ℚ)⁻¹)⁻¹ at h'
    simp only [inv_inv] at h'
    exact_mod_cast h'

theorem reciprocalAddress_invert (q : ℕ) : (reciprocalAddress q)⁻¹ = (q : ℚ) := by
  change ((q : ℚ)⁻¹)⁻¹ = (q : ℚ)
  exact inv_inv _

/-- The cutoff is half-open in the opposite direction on the reciprocal axis. -/
theorem reciprocal_bounds (X q : ℕ) (hX : 0 < X) (hq : 0 < q) :
    ((X : ℚ)⁻¹ ≤ reciprocalAddress q ∧ reciprocalAddress q < 2 / (X : ℚ)) ↔
      ((X : ℚ) / 2 < (q : ℚ) ∧ (q : ℚ) ≤ X) := by
  have hX' : (0 : ℚ) < X := by exact_mod_cast hX
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  change ((X : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ ∧ (q : ℚ)⁻¹ < 2 / (X : ℚ)) ↔
    ((X : ℚ) / 2 < (q : ℚ) ∧ (q : ℚ) ≤ X)
  rw [← one_div (X : ℚ), ← one_div (q : ℚ),
    div_le_div_iff₀ hX' hq', div_lt_div_iff₀ hq' hX',
    div_lt_iff₀ (by norm_num : (0 : ℚ) < 2)]
  simp only [one_mul, mul_comm (q : ℚ) 2]
  exact and_comm

/-- Multiply the inverse-radius tooth by the squared shell radius to retain its phase. -/
theorem restore_integer_radius (q : ℕ) (hq : q ≠ 0) (phase : ℂ) :
    (q : ℂ) ^ 2 * ((q : ℂ)⁻¹ * phase) = (q : ℂ) * phase := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- The reciprocal band carries the same integer signs after inverting each address. -/
theorem moebius_sum_on_reciprocal_addresses (band : Finset ℕ) :
    (∑ r ∈ band.map reciprocalAddress, (μ ((r⁻¹).num.natAbs) : ℤ)) =
      ∑ q ∈ band, (μ q : ℤ) := by
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro q _
  simp [reciprocalAddress_invert]

#print axioms reciprocalAddress_invert
#print axioms reciprocal_bounds
#print axioms restore_integer_radius
#print axioms moebius_sum_on_reciprocal_addresses

end FVLT.IntegerReciprocalBand
