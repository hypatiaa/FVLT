import ConductorBridge
import FranelEnergy

namespace Ratioque.ConductorBridge

/-- At B=1 the full two-dimensional conductor readout is exactly twelve
times the normalized Farey rank-discrepancy energy on the same cutoff. -/
theorem sum_efull2_eq_twelve_franel (X L : ℕ) (hX : 1 ≤ X) (hL : 0 < L)
    (hdiv : ∀ a ∈ Finset.Icc 1 X, a ∣ L) :
    ∑ q ∈ L.divisors, Efull2 L q (mertensComb 1 X L) =
      12 * Ratioque.Franel.franelEnergy X := by
  rw [sum_efull2_mertensComb 1 X L hL hdiv, Ratioque.Franel.franelEnergy_eq_coherent_energy hX]
  ring

end Ratioque.ConductorBridge

#print axioms Ratioque.ConductorBridge.sum_efull2_eq_twelve_franel
