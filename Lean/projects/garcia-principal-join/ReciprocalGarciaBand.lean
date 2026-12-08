import GarciaBalance
import IntegerReciprocalBand

/-! Attach the reciprocal reindexing to the actual García denominator band. -/

noncomputable section

open scoped ArithmeticFunction.Moebius BigOperators

namespace FVLT.IntegerReciprocalBand

theorem reciprocal_moebius_sum_eq_garcia_band (X : ℕ) :
    (((∑ r ∈ (AtlasPairs.denominatorBand X).map reciprocalAddress,
      (μ ((r⁻¹).num.natAbs) : ℤ)) : ℤ) : ℝ) = AtlasPairs.bandSum X := by
  rw [moebius_sum_on_reciprocal_addresses, Int.cast_sum, AtlasPairs.bandSum]

#print axioms reciprocal_moebius_sum_eq_garcia_band

end FVLT.IntegerReciprocalBand
