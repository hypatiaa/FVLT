import Mod9Energy
open MeasureTheory Filter Topology Mod9Energy
noncomputable section
def band253 (t : ℝ) : ℂ :=
  let n := ⌊Real.exp t⌋₊
  if t < 0 then 0 else (Real.exp (-t/2) : ℂ) * Wc (A n) (B n) (C n)
def lap253 (z : ℂ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-z * t) * band253 t
def win253 (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (1-|u|)*Real.cos (Real.pi*u) + Real.sin (Real.pi*|u|)/Real.pi else 0
def ker253 (t : ℝ) : ℝ :=
  4*Real.pi*120 * Real.cos (120*t/2)^2 / (Real.pi^2-(120*t)^2)^2
def conv253 (Y : ℝ) : ℂ :=
  ∫ u : ℝ, (ker253 (Y-u) : ℂ) * band253 u
def wave253 (r : Fin 158 → ℂ) (γ : Fin 158 → ℝ) (Y : ℝ) : ℂ :=
  ∑ k, (win253 (γ k/120) : ℂ) * r k * Complex.exp ((γ k * Y : ℝ) * Complex.I)
open MeasureTheory Filter Topology
theorem fromComplex253 (f g : ℝ → ℂ)
    (h : Tendsto (fun t => f t - g t) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ Y₁ : ℝ, ∀ Y ≥ Y₁,
      |Real.sqrt 2 * (f Y).re - Real.sqrt 2 * (g Y).re| ≤ δ ∧
      |Real.sqrt 2 * (f Y).im - Real.sqrt 2 * (g Y).im| ≤ δ := by
  intro δ hδ
  have ha := (((Complex.continuous_re.tendsto 0).comp h).const_mul (Real.sqrt 2)).abs
  have hb := (((Complex.continuous_im.tendsto 0).comp h).const_mul (Real.sqrt 2)).abs
  simp only [Function.comp_def,Complex.zero_re, Complex.zero_im, mul_zero, abs_zero] at ha hb
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ha.eventually (gt_mem_nhds hδ)).and
    (hb.eventually (gt_mem_nhds hδ)))
  refine ⟨N, fun Y hy => ?_⟩
  obtain ⟨p,q⟩ := hN Y hy
  simpa only [Complex.sub_re, Complex.sub_im, mul_sub] using And.intro p.le q.le
#print axioms fromComplex253

