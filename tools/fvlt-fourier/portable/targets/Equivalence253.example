import Scaling253
open MeasureTheory Filter Topology

theorem convolutionIff253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (hi : ∀ Y : ℝ, Integrable (fun u : ℝ => (ker253 (Y-u) : ℂ) * band253 u)) :
    Tendsto (fun Y => conv253 Y - wave253 r γ Y) atTop (𝓝 0) ↔
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |(∫ u : ℝ, ker253 (Y-u) * wx253 u) - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |(∫ u : ℝ, ker253 (Y-u) * wy253 u) - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ := by
  refine ⟨coordinateInput253 r γ hi, ?_⟩
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs : 0 < Real.sqrt 2 := by positivity
  obtain ⟨N,hn⟩ := h (Real.sqrt 2 * (ε / 3)) (by positivity)
  refine ⟨N,fun Y hy => ?_⟩
  have b := hn Y hy
  rw [(scale253 Y (hi Y)).1, (scale253 Y (hi Y)).2, ← mul_sub, ← mul_sub,
    abs_mul, abs_mul, abs_of_pos hs] at b
  have a := le_of_mul_le_mul_left b.1 hs
  have c := le_of_mul_le_mul_left b.2 hs
  rw [dist_zero_right]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im]
  linarith
#print axioms convolutionIff253
