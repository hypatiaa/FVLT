import PivotShellGauge

/-! Scalar normalization on a Hermitian norm chart, including nonsplit charts.
The scalar is in the fixed field, so it scales the norm quadratically. -/

open Function MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace Liu.PivotGlue

open Liu.FloorHaar Liu.WeightedHaar

variable {K X : Type*} [NontriviallyNormedField K] [LocallyCompactSpace K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [MeasurableSpace X]

set_option linter.overlappingInstances false in
/-- Normalizing the whole vector by a fixed-field scalar transports the ambient
shell to the prescribed fibre gauge. The chart coefficient scales linearly,
and the norm remainder scales quadratically. -/
theorem map_quadraticPivotNormShell
    (μX : Measure X) [SFinite μX] (μ : Measure K) [μ.IsAddHaarMeasure] [Regular μ] [SigmaFinite μ]
    (a : X → Kˣ) (b : X → K) (ha : Measurable fun x => (a x : K))
    (hb : Measurable b) (hd : Measurable fun x => distribHaarChar K (a x)⁻¹)
    (I : Set K) (hI : MeasurableSet I) (β : K) (c : K → K) (hc : Measurable c)
    (scale : K → X → X) (hscaleMeas : Measurable (uncurry scale))
    (hc0 : ∀ s ∈ I, c s ≠ 0) (hcβ : ∀ s ∈ I, c s ^ 2 * s = β)
    (hlinear : ∀ s ∈ I, ∀ x, (a (scale s x) : K) = c s * (a x : K))
    (hquad : ∀ s ∈ I, ∀ x, b (scale s x) = c s ^ 2 * b x)
    (hscale : ∀ s ∈ I, MeasurePreserving (scale s)
      (μX.withDensity fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞))
      (μX.withDensity fun x => (distribHaarChar K (a x)⁻¹ : ℝ≥0∞))) :
    let Q (z : X × K) := (a z.1 : K) * z.2 + b z.1
    let normalize (z : X × K) := (scale (Q z) z.1, c (Q z) * z.2)
    Measure.map normalize ((μX.prod μ).restrict (Q ⁻¹' I)) =
      μ I • splitFibreGauge μX a b β := by
  dsimp only
  let Q (z : X × K) := (a z.1 : K) * z.2 + b z.1
  let normalize (z : X × K) := (scale (Q z) z.1, c (Q z) * z.2)
  have hQ : Measurable Q := ((ha.comp measurable_fst).mul measurable_snd).add
    (hb.comp measurable_fst)
  have hn : Measurable normalize :=
    (hscaleMeas.comp (hQ.prodMk measurable_fst)).prodMk ((hc.comp hQ).mul measurable_snd)
  change Measure.map normalize ((μX.prod μ).restrict (Q ⁻¹' I)) = _
  refine map_normShell_eq_smul_splitFibreGauge μX μ a b ha hb hd I hI β normalize hn scale hscale ?_
  intro s hs x
  have hQsolve : Q (solve a b s x) = s := solve_norm_value a b s x
  unfold normalize
  rw [hQsolve]
  apply Prod.ext
  · rfl
  · change c s * ((s - b x) / (a x : K)) = (β - b (scale s x)) / (a (scale s x) : K)
    rw [hlinear s hs, hquad s hs, ← hcβ s hs]
    have ha0 := (a x).ne_zero
    have hc0' := hc0 s hs
    field_simp

#print axioms map_quadraticPivotNormShell

end Liu.PivotGlue
