import OpenAIInputs
import CharacterFourMap
import ConductorMap
import FourierMap

namespace ZeroFreeAtlas.Joined

open AtlasLog.ConductorFour RHConnections.CoherentEnergyMeasure MeasureTheory
open Ratioque.ConductorBridge

theorem chi4_gap :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, 0 < β → β < 1 → chi4.LFunction (β : ℂ) = 0 →
      β ≤ 1 - c / Real.log 4 := by
  obtain ⟨c, hc, h⟩ := upstream_real_gap
  exact ⟨c, hc, fun _ => chi4_real_zero_gap h⟩

theorem remaining_strip : Ratioque.CrystalBridge.EveryCharacter ↔ MiddleStrip :=
  everyCharacter_iff_middle upstream_right_strip

theorem phase_energy {B : ℕ} (hB : 1 ≤ B) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      (∫ ω, ‖D B X ω‖ ^ 2 ∂primeTorusMeasure) ≤ C * (X : ℝ) ^ (7/4 + ε) :=
  prime_phase_seven_fourths upstream_zeta_strip hB

theorem conductor_energy (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X → ∀ L : ℕ, 0 < L →
      (∀ a ∈ Finset.Icc 1 X, a ∣ L) →
      ∑ q ∈ L.divisors, Efull2 L q (mertensComb B X L) ≤ C * (X : ℝ) ^ (7/4 + ε) :=
  conductor_total_seven_fourths upstream_zeta_strip B hε

end ZeroFreeAtlas.Joined
