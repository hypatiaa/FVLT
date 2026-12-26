import Trace253
import Pole253
open MeasureTheory Filter Topology Complex
noncomputable section

theorem assemble253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ) (H : ℂ → ℂ)
    (hk : Integrable kerFixed253)
    (hf : ∀ k, (∫ t : ℝ, mode253 (γ k) t) = (win253 (γ k/120) : ℂ))
    (split : ∀ Y, conv253 Y = (2 * (Real.pi : ℂ))⁻¹ * remainder253 H Y +
      ∑ k, r k * poleConv253 (γ k) Y) :
    Tendsto (fun Y => conv253 Y - wave253 r γ Y) atTop (𝓝 0) := by
  have hp : Tendsto (fun Y => ∑ k, r k * (poleConv253 (γ k) Y -
      osc253 (γ k) Y * ↑(win253 (γ k/120)))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun k _ =>
      (poleLimit253 (γ k) hk (hf k)).const_mul (r k))
  have hr := (remainderDecay253 H).const_mul (2 * (Real.pi : ℂ))⁻¹
  rw [mul_zero] at hr
  have h := hr.add hp
  rw [zero_add] at h
  apply h.congr'
  filter_upwards with Y
  rw [split, wave253, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  unfold osc253
  ring

theorem coordinatesFinal253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ) (H : ℂ → ℂ)
    (hk : Integrable kerFixed253)
    (hf : ∀ k, (∫ t : ℝ, mode253 (γ k) t) = (win253 (γ k/120) : ℂ))
    (split : ∀ Y, conv253 Y = (2 * (Real.pi : ℂ))⁻¹ * remainder253 H Y +
      ∑ k, r k * poleConv253 (γ k) Y) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |Real.sqrt 2 * (conv253 Y).re - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |Real.sqrt 2 * (conv253 Y).im - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ :=
  fromComplex253 _ _ (assemble253 r γ H hk hf split)
#print axioms coordinatesFinal253
