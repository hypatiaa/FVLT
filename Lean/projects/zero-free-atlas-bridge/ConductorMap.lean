import ConductorBridge
import ZeroDomains

namespace ZeroFreeAtlas

open RHConnections Ratioque.ConductorBridge

/-- The same constant works for every admissible host length at a given B and ε. -/
theorem conductor_total_seven_fourths (hz : ZetaStrip) (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X → ∀ L : ℕ, 0 < L →
      (∀ a ∈ Finset.Icc 1 X, a ∣ L) →
      ∑ q ∈ L.divisors, Efull2 L q (mertensComb B X L) ≤ C * (X : ℝ) ^ (7/4 + ε) := by
  obtain ⟨C, hC, h⟩ := (ArithmeticFourierInversion.fixed_strip_iff_fourier_energy_power B
    (a := (7/8 : ℝ)) (by norm_num) (by norm_num)).mp hz ε hε
  refine ⟨C, hC, fun X hX L hL hdiv => ?_⟩
  rw [sum_efull2_mertensComb B X L hL hdiv]
  have bound := (le_abs_self _).trans (h X hX)
  norm_num at bound ⊢
  exact bound

#print axioms conductor_total_seven_fourths

end ZeroFreeAtlas
