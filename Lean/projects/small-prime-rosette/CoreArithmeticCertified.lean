import CoreArithmeticMoments
import CoreArithmeticBins

namespace Rosette.CoreArithmetic

/-- The two fourth moments for the actual small-prime coefficients at X = 1000.
Any set D containing every product is valid, including the full product image. -/
theorem sum_bucketSquares1000 (D : Finset ℕ)
    (hD : ∀ x ∈ coeffs 1000, ∀ y ∈ coeffs 1000, x.1*y.1 ∈ D) :
    (∑ n ∈ D, (signedBucket (coeffs 1000) n)^2) = 3507382 ∧
    (∑ n ∈ D, (unsignedBucket (coeffs 1000) n)^2) = 8172470 := by
  have hg : ∀ x ∈ coeffs 1000, x.1%61 ≠ 0 := by
    simpa only [coeffs1000_eq] using table1000_invertible
  have hs := (fourthShards_eq false (coeffs 1000) D hg hD).symm
  have hu := (fourthShards_eq true (coeffs 1000) D hg hD).symm
  exact ⟨by simpa [select,classSum,fourthShards1000] using hs,
         by simpa [select,classSum,fourthShards1000] using hu⟩

/-- Each collision of positive and negative mass saves four times their
product. The total saved at cutoff 1000 is 4,665,088. -/
theorem signSavings1000 (D : Finset ℕ)
    (hD : ∀ x ∈ coeffs 1000, ∀ y ∈ coeffs 1000, x.1*y.1 ∈ D) :
    (∑ n ∈ D, 4*posBucket (coeffs 1000) n*negBucket (coeffs 1000) n) = 4665088 := by
  simp_rw [← signed_saving]
  rw [Finset.sum_sub_distrib, (sum_bucketSquares1000 D hD).1, (sum_bucketSquares1000 D hD).2]
  norm_num

#print axioms sum_bucketSquares1000
#print axioms signSavings1000

end Rosette.CoreArithmetic
