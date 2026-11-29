import ZeroDomains
import CoherentEnergyRHBridge
import CrystalBridge

namespace ZeroFreeAtlas

open RHConnections RHConnections.CoherentEnergyMeasure MeasureTheory

theorem everyCharacter_iff_middle (h : RightStrip) :
    Ratioque.CrystalBridge.EveryCharacter ↔ MiddleStrip := by
  constructor
  · intro hAll q _ χ s hs _ hp
    exact hAll q χ s hs hp
  · intro hm q _ χ s hs hp
    by_cases hr : (7 / 8 : ℝ) < s.re
    · exact h q χ s hr (fun p => hp.elim (fun hn => hn p.1) (fun hn => hn p.2))
    · exact hm q χ s hs (le_of_not_gt hr) hp

theorem prime_phase_seven_fourths (hz : ZetaStrip) {B : ℕ} (hB : 1 ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      (∫ ω, ‖D B X ω‖ ^ 2 ∂primeTorusMeasure) ≤ C * (X : ℝ) ^ (7 / 4 + ε) := by
  have he := (fixed_strip_iff_coherent_energy_measure_power hB
    (a := (7/8 : ℝ)) (by norm_num) (by norm_num)).mp hz
  norm_num at he ⊢
  exact he

#print axioms everyCharacter_iff_middle
#print axioms prime_phase_seven_fourths
#print axioms realGap_of_rightStrip
#print axioms real_zero_distance

end ZeroFreeAtlas
