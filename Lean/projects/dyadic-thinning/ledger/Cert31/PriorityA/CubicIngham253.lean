import Reduction253
import NeonL1
open MeasureTheory Filter Topology Complex
noncomputable section
theorem inverseFixed253 : inv253 := by
  intro y
  rw [← kerFixed253_invFourier_Icc y]
  unfold invTwoPi253 seg253
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  dsimp only [wt253,osc253]
  rw [mul_comm y, mul_comm]
theorem forwardFixed253 (g : ℝ) (_ : |g| < 120) :
    (∫ t : ℝ, mode253 g t) = (win253 (g/120) : ℂ) :=
  kerFixed253_fourier g
end

open Filter Topology
theorem cubicIngham (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (bounded : ∃ B : ℝ, ∀ t, ‖band253 t‖ ≤ B)
    (inside : ∀ k, |γ k| < 120)
    (H : ℂ → ℂ) (hc : ContinuousOn H {z | 0 ≤ z.re ∧ z.re ≤ 1/4 ∧ |z.im| ≤ 120})
    (poles : ∀ z : ℂ, 0 < z.re → z.re ≤ 1/4 → |z.im| ≤ 120 →
      lap253 z = H z + ∑ k, r k / (z - (γ k : ℂ)*Complex.I)) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |Real.sqrt 2 * (conv253 Y).re - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |Real.sqrt 2 * (conv253 Y).im - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ := by
  exact fromComplex253 conv253 (wave253 r γ)
    (analyticReduction253 r γ bounded inside H hc poles kerFixed253_integrable inverseFixed253 forwardFixed253)
#print axioms cubicIngham
