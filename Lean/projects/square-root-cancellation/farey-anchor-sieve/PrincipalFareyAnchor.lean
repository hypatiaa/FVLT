import FareyAnchorGrowth
import PrincipalBand

/-! The uniform all-denominator Farey bound from the checked principal window. -/

namespace FareyAnchorSieve

theorem weightedAnchorEnergy_principal_window (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (block : Finset ℕ+),
      0 < N → (∀ q ∈ block, (q : ℕ) ≤ N) →
      weightedAnchorEnergy N block ≤ C * (N : ℝ)^(2 + ε) :=
  weightedAnchorEnergy_of_Mertens
    FVLT.AutomorphicTransfer.mertens_cancellation_from_principal_window ε hε

#print axioms weightedAnchorEnergy_principal_window

end FareyAnchorSieve
