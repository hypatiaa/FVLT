import ErgoIntegrated
import GramDominance
noncomputable section
namespace FVLT.ErgoBounds
open SignedCut.Scales.Dilation
open SignedCut.Scales.Sieve
open SignedCut.Scales.Sieve.Gram (L K)

theorem signed_le_shifted (n : ℕ) (a l k : ℕ → ℝ) (hQ : 0 < dot n k k) :
    signedUpper n a l k ≤ cauchyUpper n a l k :=
  signed_le_cauchy_of_cost n a l k hQ (Gram.direct_comparison n a l k)

theorem compare_actual (x h n : ℕ) (hx : 0 < x) (hQ : 0 < dot n (K x h) (K x h)) :
    let C := (B 2 x h 0)^2 - (B 2 x h n)^2 -
      (∑ t ∈ Finset.range n, (A 2 x h t)^2)/8 + n*(2*((h:ℝ)/x)^2)
    (∑ t ∈ Finset.range n, A 2 x h t * A 2 x h (t+1)) - C ≤
      signedUpper n (A 2 x h) (L x h) (K x h) ∧
    signedUpper n (A 2 x h) (L x h) (K x h) ≤ cauchyUpper n (A 2 x h) (L x h) (K x h) := by
  refine ⟨?_,signed_le_shifted _ _ _ _ hQ⟩
  apply le_trans _ (signed_upper n (A 2 x h) (L x h) (K x h) hQ)
  change _ ≤ dot n (A 2 x h) (model x h)
  unfold dot
  linarith only [scale_bound x h n hx]

end FVLT.ErgoBounds
