import CubicSupport
open MeasureTheory Filter Topology
noncomputable section

def wx253 (t : ℝ) := Real.sqrt 2 * (band253 t).re
def wy253 (t : ℝ) := Real.sqrt 2 * (band253 t).im

theorem scale253 (Y : ℝ)
    (hi : Integrable (fun u : ℝ => (ker253 (Y-u) : ℂ) * band253 u)) :
    (∫ u : ℝ, ker253 (Y-u) * wx253 u) = Real.sqrt 2 * (conv253 Y).re ∧
    (∫ u : ℝ, ker253 (Y-u) * wy253 u) = Real.sqrt 2 * (conv253 Y).im := by
  have a : (∫ u : ℝ, ((ker253 (Y-u) : ℂ) * band253 u).re) = (conv253 Y).re := integral_re hi
  have b : (∫ u : ℝ, ((ker253 (Y-u) : ℂ) * band253 u).im) = (conv253 Y).im := integral_im hi
  rw [← a, ← b, ← integral_const_mul, ← integral_const_mul]
  constructor <;> apply integral_congr_ae <;> filter_upwards with u <;>
    simp [wx253,wy253,Complex.mul_re,Complex.mul_im] <;> ring

theorem coordinateInput253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ)
    (hi : ∀ Y : ℝ, Integrable (fun u : ℝ => (ker253 (Y-u) : ℂ) * band253 u))
    (h : Tendsto (fun Y => conv253 Y - wave253 r γ Y) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |(∫ u : ℝ, ker253 (Y-u) * wx253 u) - Real.sqrt 2 * (wave253 r γ Y).re| ≤ δ ∧
      |(∫ u : ℝ, ker253 (Y-u) * wy253 u) - Real.sqrt 2 * (wave253 r γ Y).im| ≤ δ := by
  intro δ hd
  obtain ⟨N,hn⟩ := fromComplex253 _ _ h δ hd
  refine ⟨N, fun Y hy => ?_⟩
  rw [(scale253 Y (hi Y)).1, (scale253 Y (hi Y)).2]
  exact hn Y hy
#print axioms scale253
#print axioms coordinateInput253
