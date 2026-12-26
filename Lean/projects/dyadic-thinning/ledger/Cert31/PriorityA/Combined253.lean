import Equivalence253
import CubicIngham253
open Filter Topology MeasureTheory

/-- Interface with the two scaled integral coordinates. -/
theorem combinedCoordinates253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (inside : ∀ k, |γ k| < 120)
    (H : ℂ → ℂ) (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1/4 ∧ |z.im| ≤ 120})
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*Complex.I)) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |(∫ u : ℝ, ker253 (Y-u) * wx253 u) - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |(∫ u : ℝ, ker253 (Y-u) * wy253 u) - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ := by
  have hi : ∀ Y : ℝ, Integrable (fun u : ℝ => (ker253 (Y-u) : ℂ) * band253 u) := by
    intro Y
    obtain ⟨B,hB⟩ := bounded
    have hint : Integrable (fun u : ℝ => (kerFixed253 (Y-u) : ℂ) * band253 u) :=
      (kerFixed253_integrable.comp_sub_left Y).ofReal.mul_bdd (c := B)
        bandMeas253.aestronglyMeasurable (Filter.Eventually.of_forall hB)
    apply hint.congr
    filter_upwards [kerFixed_ae253 Y] with u hu
    simp only [hu]
  intro δ hd
  obtain ⟨N, hn⟩ := cubicIngham r γ bounded inside H hc poles δ hd
  refine ⟨N, fun Y hY => ?_⟩
  rw [(scale253 Y (hi Y)).1, (scale253 Y (hi Y)).2]
  exact hn Y hY

#print axioms combinedCoordinates253
